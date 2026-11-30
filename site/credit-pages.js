import { REPO, short } from "./register.js";
import { authorsOf, proofStandings, rankedStandings } from "./standings.js";

export const monthUTC = () => new Date().toISOString().slice(0, 7);

export function createCreditPages({
  M, T, el, nm, sym, tag, sheet, sec, pageHead, selectField, choice, table, paged,
  fmt, count, day, relSym, edgeText, fileUrl, headHref, theoremHref, personLink,
  creditOf, commitLink, toolOf, copyButton, notFound,
}) {
  const creditHref = sha => "#/credit/" + encodeURIComponent(sha);
  const metricNames = { pairs: "Pairs settled", firsts: "First proofs", bounds: "Bound records", reuse: "Reuse by others" };
  const metricNotes = {
    pairs: "Previously unsettled pairs of numbers already in the register when a contribution was accepted. Co-authors share the total equally.",
    firsts: "Distinct statements with a first formal proof here. Each confirmed co-author receives credit.",
    bounds: "First or improved direct upper and lower bounds for numbers already in the register.",
    reuse: "Current registered results whose Lean proofs use this person's work, including through local lemmas. The period selects when the downstream proof entered the register. Shared authorship is excluded.",
  };
  const contributorLinks = c => authorsOf(c).length
    ? authorsOf(c).flatMap((login, i) => [i ? ", " : null, personLink(login)]) : "Account unconfirmed";
  const evidenceLink = c => c.review ? el("a",{href:c.review},"Priority review") : el("a", { href: creditHref(c.commit) }, "Contribution record");
  const timestamped = import.meta.env?.VITE_PROOF_ARCHIVE === "timestamped";
  const archivedLink = rev => REPO + "/releases/tag/" + (timestamped ? "timestamp-" : "proofs-") + rev;
  function proofLink(decl, rev) {
    const edge = M.edgeOf.get(decl);
    return edge ? el("a", { href: theoremHref(decl) }, nm(edgeText(edge))) :
      el("a", { href: REPO + "/tree/" + rev + "/Googology" }, short(decl));
  }
  function recentlyAccepted() {
    return Object.values(M.credits.editions).sort((a,b) => (b.accepted || b.date).localeCompare(a.accepted || a.date));
  }

  function firstProofSlot(task, showLink = true) {
    const subject = [nm(M.name(task.A)), sym(relSym(task)), nm(M.name(task.B))];
    const gains = M.confirmedByBound(task.A, task.B);
    const reverse = task.kind === "open" ? M.confirmedByBound(task.B, task.A) : gains;
    const range = gains === reverse ? fmt(gains) : fmt(Math.min(gains, reverse)) + "–" + fmt(Math.max(gains, reverse));
    return el("section", { class: "sheet credit-slot" },
      tag(task.kind === "claimed" ? "From the literature" : "Open comparison"),
      showLink ? el("h2", {}, el("a", { href: task.href }, subject)) : null,
      el("dl", { class: "facts" },
        el("dt", {}, "First formal proof"), el("dd", { class: "vacancy" }, "Open"),
        task.rel === "eq" ? null : [el("dt", {}, "Pairs a proof could settle"), el("dd", {}, range)]),
      showLink ? el("a", { class: "btn signal", href: task.href }, "Take this comparison →") : null);
  }

  function profileImpact(login) {
    const matches = name => name.toLowerCase() === login.toLowerCase();
    const history = recentlyAccepted().filter(e => authorsOf(e).some(matches));
    const record = proofStandings(M.credits, null).find(p => matches(p.login));
    const works = M.byPerson.get(login.toLowerCase()).theorems.map(e => ({e, reuse: (M.reusedBy.get(e.decl) || []).length}))
      .sort((a,b) => b.reuse - a.reuse || a.e.decl.localeCompare(b.e.decl));
    return [
      sheet("Research impact", el("dl",{class:"facts"}, Object.entries(metricNames).flatMap(([k,label]) =>
        [el("dt",{},label), el("dd",{class:"fig"},fmt(record?.[k] || 0))]))),
      history.length ? sheet("Contribution history", table(["Accepted","First statements","Pairs settled","Bound records"],history,
        e => el("tr",{},el("td",{},el("a",{href:creditHref(e.commit)},day(e.accepted || e.date))),el("td",{},fmt(e.proofs.length)),
          el("td",{},fmt(e.pairs)),el("td",{},fmt(e.bounds.length))))) : null,
      works.some(w => w.reuse) ? sheet("Work that later proofs use",el("ul",{class:"plain"},works.filter(w => w.reuse).slice(0,5).map(({e,reuse}) =>
        el("li",{},proofLink(e.decl,M.g.revision)," · used in " + count(reuse,"proof"))))) : null];
  }

  function standingsTable(rows, key, limit) {
    const ranked = rankedStandings(rows, key);
    if (!ranked.length) return el("p", { class: "empty" }, "No credited " + metricNames[key].toLowerCase() + " in this period.");
    const fields = limit ? [key] : [key, ...Object.keys(metricNames).filter(k => k !== key)];
    return table(["Rank", "Contributor", ...fields.map(k => metricNames[k])], limit ? ranked.slice(0,limit) : ranked, p =>
      el("tr", {}, el("td", { class: "fig" }, "#" + p.rank), el("td", {}, personLink(p.login)),
        fields.map(k => el("td", { class: "fig" }, fmt(p[k])))), 35);
  }

  function leaderboardPage() {
    const month = monthUTC();
    let period = proofStandings(M.credits, month).some(p => p.pairs) ? month : "", metric = "pairs";
    const results = el("div", { "aria-live": "polite" });
    const draw = () => results.replaceChildren(el("p", { class: "fine credit-note" }, metricNotes[metric]),
      ...[standingsTable(proofStandings(M.credits, period), metric)].flat(Infinity));
    const entries = [...Object.values(M.credits.editions), ...M.credits.submissions];
    const months = [...new Set([monthUTC(), ...entries.map(e => (e.accepted || e.date).slice(0,7))])].sort().reverse();
    const controls = el("div", { class: "controls" },
      selectField("Period (UTC)", [{ value: "", label: "All time" }, ...months.map(value => ({ value, label: value }))], o => { period = o.value; draw(); }, period),
      choice("Rank by", Object.entries(metricNames).map(([value,label]) => ({value,label})), o => { metric = o.value; draw(); }));
    draw();
    const editions = recentlyAccepted();
    return { title: "Leaderboard · Googology", nav: "people", nodes: [
      pageHead(null, "Proof leaderboard", "Follow the people who establish comparisons, tighten bounds and lay the groundwork for later proofs."),
      controls, sheet(null, results),
      sec("", "Contribution records", "Each entry links to the accepted source and shows the effect it had on the register at the time."),
      sheet(null, table(["Accepted", "Contributors", "First statements added", "Pairs settled"], editions, e =>
        el("tr", {}, el("td", {}, el("a", { href: creditHref(e.commit) }, day(e.accepted || e.date))),
          el("td", {}, contributorLinks(e)), el("td", {class:"fig"}, fmt(e.proofs.length)), el("td", {class:"fig"}, fmt(e.pairs))))),
      sec("", "Contributors"), sheet(null, table(["Contributor", "First proofs", "Definitions", "Claims", "Lemmas", "Reviews and handoffs"], M.credits.people,
        p => el("tr", {}, el("td", {}, personLink(p.login)), el("td", {}, fmt(p.theorems)), el("td", {}, fmt(p.numbers)), el("td", {}, fmt(p.claims)),
          el("td", {}, fmt(p.lemmas || 0)), el("td", {}, fmt((p.reviews || 0) + (p.handoffs || 0)))))),
      el("a", { class: "more", href: "#/contribute" }, "Submit a proof →")] };
  }

  function contributionPage(sha) {
    const e = M.credits.editions[sha];
    if (!e) return notFound("There is no contribution recorded at this revision.");
    const names = (list, draw) => paged(list, x => el("li", {}, draw(x)), { step: 25, into: el("ul", { class: "plain" }) });
    const list = (list, draw) => { const {box,foot} = names(list,draw); return [box,foot]; };
    return { title: "Contribution " + sha.slice(0,8) + " · Googology", nav: "people", nodes: [
      pageHead([el("a", {href:"#/people"}, "Leaderboard")], "Contribution record", null, [contributorLinks(e), " · ", day(e.accepted || e.date)]),
      el("div", {class:"detail"}, el("div", {class:"col"},
        sheet("Effect at acceptance", el("h2", {}, count(e.pairs, "pair") + " settled"),
          el("p", {}, "Counted once across this contribution, among numbers already registered at its start."),
          e.examples.length ? list(e.examples, ([a,b]) => {
            const x = M.classOf.get(a), y = M.classOf.get(b);
            return x && y && x !== y ? el("a", {href:M.pairHref(x,y)}, nm(T(a)), " and ", nm(T(b))) : [nm(T(a)), " and ", nm(T(b))];
          }) : null),
        e.proofs.length ? sheet("First statements added", list(e.proofs, d => proofLink(d,sha))) : null,
        e.bounds.length ? sheet("Bound records", list(e.bounds, r => [nm(T(r.target)), " · " + r.kind + " " + r.side + " bound · ", proofLink(r.decl,sha),
          r.previous.length ? " (previous: " + r.previous.map(T).join(", ") + ")" : null])) : null,
        e.numbers.length ? sheet("Definitions", list(e.numbers, d => M.headOf.has(d) ? el("a",{href:headHref(d)}, nm(M.headOf.get(d).title)) : short(d))) : null,
        e.claims.length ? sheet("Claims recorded", list(e.claims, d => proofLink(d,sha))) : null),
        el("div",{class:"col side"},sheet("Evidence", el("dl",{class:"facts"},
          el("dt",{},"Contributors"),el("dd",{},contributorLinks(e)),
          el("dt",{},e.checked ? "Checked submission received" : e.pr ? "Merged on GitHub" : "Git committer time"),el("dd",{},e.date),
          e.checked ? [el("dt",{},"Successful check"),el("dd",{},el("a",{href:REPO+"/actions/runs/"+e.checked},"Run "+e.checked))] : null,
          e.pr ? [el("dt",{},"Pull request"),el("dd",{},el("a",{href:REPO+"/pull/"+e.pr},"#"+e.pr))] : null,
          e.head ? [el("dt",{},"Submitted revision"),el("dd",{},el("a",{href:REPO+"/commit/"+e.head},e.head.slice(0,12)))] : null,
          el("dt",{},"Accepted source"),el("dd",{},commitLink(e)),
          e.base ? [el("dt",{},"Previous register"),el("dd",{},el("a",{href:REPO+"/commit/"+e.base},e.base.slice(0,12)))] : null,
          toolOf(e) ? [el("dt",{},"Tools declared"),el("dd",{},toolOf(e))] : null))))] };
  }

  function proofEvidence(e) {
    const c = creditOf(e.decl);
    const creditedProof = e.status === "proved" && c?.role === "proved";
    const records = M.credits.priority.filter(r => r.decl === e.decl && r.meaning === e.meaning);
    const independent = M.credits.submissions.filter(r => r.decl === e.decl && r.meaning === e.meaning);
    const replaced = new Set(records.map(r => r.supersedes));
    const archive = M.g.revision && archivedLink(M.g.revision);
    const usedBy = M.reusedBy.get(e.decl) || [];
    const citation = creditedProof && M.g.revision ? [authorsOf(c).map(s => "@"+s).join(", "), edgeText(e),
      "Googology, Lean "+M.g.lean, "first recorded here "+c.date.slice(0,10),
      c.pr ? REPO+"/pull/"+c.pr : REPO+"/commit/"+c.commit,
      c.filed ? "Proof in this edition by "+authorsOf(c.filed).map(s=>"@"+s).join(", ") : null, fileUrl(e), archive].filter(Boolean).join(". ") : null;
    function links(ds) {
      const {box,foot} = paged(ds, d => el("li",{},proofLink(d,M.g.revision)), {step:16, into:el("ul",{class:"plain"})});
      return [box,foot];
    }
    return [
      sheet("Who established this result?",
        el("dl", {class:"facts"}, el("dt",{},"First formal proof here"),
          el("dd",{}, creditedProof ? [contributorLinks(c), " · ", evidenceLink(c)] : e.status === "proved" ? "Attribution unavailable" : el("span",{class:"vacancy"},"Open")),
          c?.simultaneous ? [el("dt",{},"Same recorded submission time"),el("dd",{},c.simultaneous.map(s => [contributorLinks(s)," · ",evidenceLink(s)]))] : null,
          c?.filed ? [el("dt",{},"Proof in this file"),el("dd",{},contributorLinks(c.filed)," · ",evidenceLink(c.filed))] : null,
          (c?.recorded || c?.role === "recorded") ? [el("dt",{},"Claim recorded by"), el("dd",{},contributorLinks(c.recorded || c))] : null,
          (e.source || c?.recorded?.source) ? [el("dt",{},"Recorded source"),el("dd",{},e.source || c.recorded.source)] : null),
        el("h3", {class:"credit-subtitle"}, "Published mathematical work"),
        records.length ? records.map(r => el("p",{}, el("strong",{},r.authors.join(", ")), " · " + r.kind + " · " + r.published,
          replaced.has(r.id) ? " · superseded" : "", el("br"),el("a",{href:r.url,rel:"noopener"},r.title), " · ",r.locator,
          el("br"),el("small",{},"Source checked " + r.reviewed + " by " + r.reviewer))) :
          el("p",{class:"fine"},"Priority in the literature is open for source review."),
        independent.map(r => el("p",{},contributorLinks(r)," · independently submitted ",day(r.date)," · ",
          el("a",{href:REPO+"/actions/runs/"+r.checked},"Successful check")," · ",evidenceLink(r),
          M.g.revision ? [" · ",el("a",{href:REPO+"/blob/"+M.g.revision+"/credit/submissions/"+r.head+".patch"},"Archived submitted proof")] : null)),
        el("a",{class:"more",href:REPO+"/issues/new?title="+encodeURIComponent("Prior work on "+e.decl)},"Submit a source or correction →")),
      creditedProof ? sheet("Citation and verification", citation ? [
        el("p",{},contributorLinks(c),". ",nm(edgeText(e)),". Googology."),
        el("div",{class:"actions"},Object.assign(copyButton(citation,"Copy citation"),{className:"btn ghost small"}),
          el("a",{class:"btn ghost small",href:archive},timestamped ? "Timestamped proof archive ↗" : "Signed proof archive ↗")),
        el("p",{class:"fine"},el("a",{href:fileUrl(e)},"Exact source")," · Lean "+M.g.lean+" · "+M.g.revision.slice(0,12))] :
        el("p",{class:"fine"},"A committed build supplies the versioned citation.")) : null,
      c?.uses?.length ? sheet("Builds on these proofs",links(c.uses)) : null,
      usedBy.length ? sheet("Used in "+count(usedBy.length,"registered proof"),links(usedBy)) : null];
  }

  return { contributorLinks, evidenceLink, firstProofSlot, profileImpact,
    standingsTable, leaderboardPage, contributionPage, proofEvidence };
}
