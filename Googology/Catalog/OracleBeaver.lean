import Googology.Catalog.BusyBeaverSteps
import Googology.Notation.OracleMachine

/-!
# Oracle Busy Beaver functions

The ordinary Busy Beaver BB₀ is the longest halting time S(n) on a blank tape. Each oracle
level gives the contestants a stronger question they can ask in one step. At level one they
can decide ordinary halting. At level two they can decide halting for level-one machines.
At ω a single machine can choose a different finite level for each question.

At three states ordinary BB has value 21, while TREE(3) exceeds Graham's number. At all
sufficiently large inputs ordinary BB exceeds TREE, whose finite search eventually finishes.
The higher Busy Beaver functions repeat this jump in growth for machines with stronger oracles.

Scott Aaronson's *The Busy Beaver Frontier*, §3, describes these growth rates and leaves the
query convention open. Here queries read a binary integer to the right starting at the head,
least significant bit first. A yes/no answer selects the next state without moving the head.
Program codes use natural-number pairing. These choices fix the values at particular inputs.
Each value is finite because a fixed state count allows only finitely many transition tables.
-/

namespace Googology

private noncomputable def oracleTime (oracle : OracleBeaver.Oracle) : Fn :=
  fun n => (OracleBeaver.longest oracle n : ℕ∞)

private theorem oracleTime_finite (oracle : OracleBeaver.Oracle) : Fn.AllFinite (oracleTime oracle) :=
  fun _ => ENat.natCast_ne_top _

/-- Ordinary machines keep their states and running times when they ignore the oracle. -/
private theorem steps_le_oracleTime (oracle : OracleBeaver.Oracle) :
    Fn.LeFrom 0 busyBeaverSteps (oracleTime oracle) := by
  intro n _
  cases n with
  | zero => rfl
  | succ n =>
    apply Nat.cast_le.mpr
    apply Finset.sup_le
    intro M _
    have h := OracleBeaver.steps_le_longest oracle (OracleBeaver.lift M)
    classical
    simpa [OracleBeaver.steps, OracleBeaver.Halts, OracleBeaver.run_lift, Beaver.steps] using h

/-- BB₁(n) is the longest halting time of an n-state binary machine that can ask whether a
program halts on a blank tape. For example, knowing ordinary BB lets one answer that question
by running the program up to its time limit. Even with those answers, no algorithm computes
BB₁ at every input. Aaronson, The Busy Beaver Frontier (2020), §3. -/
@[googol_node "Super Busy Beaver BB₁({})"]
noncomputable def busyBeaverOneJump : Fn := oracleTime (OracleBeaver.finiteJump 1)

/-- BB₂(n) gives an n-state machine an oracle for whether machines equipped with the ordinary
halting oracle will halt. This second jump is often called SUPERHALT. Take the maximum running
time over the tables that halt. Aaronson, The Busy Beaver Frontier (2020), §3. -/
@[googol_node "Oracle Busy Beaver BB₂({})"]
noncomputable def busyBeaverTwoJumps : Fn := oracleTime (OracleBeaver.finiteJump 2)

/-- BB₃(n) is the maximum halting time when a contestant can decide whether a machine with the
second-jump oracle halts. The same construction defines BBₖ for every finite level k ≥ 1.
Aaronson, The Busy Beaver Frontier (2020), §3. -/
@[googol_node "Oracle Busy Beaver BB₃({})"]
noncomputable def busyBeaverThreeJumps : Fn := oracleTime (OracleBeaver.finiteJump 3)

/-- BBω(n) takes the longest halting run with access to all finite jumps. Each question
encodes a pair (k, e) and receives the answer of jump k on program code e. The machine may
choose k during its run. The input n still counts active states. Aaronson, The Busy Beaver
Frontier (2020), §3. -/
@[googol_node "Limit Busy Beaver BB_{ω}({})"]
noncomputable def busyBeaverOmega : Fn := oracleTime OracleBeaver.omegaJump

@[googol_edge] theorem busyBeaverOneJump_finite : Fn.AllFinite busyBeaverOneJump :=
  oracleTime_finite _

@[googol_edge] theorem busyBeaverTwoJumps_finite : Fn.AllFinite busyBeaverTwoJumps :=
  oracleTime_finite _

@[googol_edge] theorem busyBeaverThreeJumps_finite : Fn.AllFinite busyBeaverThreeJumps :=
  oracleTime_finite _

@[googol_edge] theorem busyBeaverOmega_finite : Fn.AllFinite busyBeaverOmega :=
  oracleTime_finite _

@[googol_edge] theorem busyBeaverSteps_le_oneJump : Fn.LeFrom 0 busyBeaverSteps busyBeaverOneJump :=
  steps_le_oracleTime _

@[googol_edge] theorem busyBeaverSteps_le_twoJumps : Fn.LeFrom 0 busyBeaverSteps busyBeaverTwoJumps :=
  steps_le_oracleTime _

@[googol_edge] theorem busyBeaverSteps_le_threeJumps : Fn.LeFrom 0 busyBeaverSteps busyBeaverThreeJumps :=
  steps_le_oracleTime _

@[googol_edge] theorem busyBeaverSteps_le_omega : Fn.LeFrom 0 busyBeaverSteps busyBeaverOmega :=
  steps_le_oracleTime _

end Googology
