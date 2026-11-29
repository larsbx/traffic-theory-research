import Lean.Elab.Command
import Lean.Util.CollectAxioms
import BMLProb

open Lean Elab Command

-- The probability layer may use Mathlib, but only the three standard axioms.
run_cmd do
  let env ← getEnv
  let required : Array Name := #[
    ``BML.Prob.prob_forall, ``BML.Prob.prob_true, ``BML.Prob.prob_mono,
    ``BML.Prob.prob_forall_column, ``BML.Prob.prob_plug_no_lone,
    ``BML.Prob.jamProb_lower_bound, ``BML.Prob.thin_lower_bound,
    ``BML.Prob.prob_exists_fullNorthColumn, ``BML.Prob.jamProb_upper_bound,
    ``BML.Prob.prob_forall_dep, ``BML.Prob.prob_eq_sum_fibers, ``BML.Prob.prob_east_card_eq,
    ``BML.Prob.prob_east_count_ge, ``BML.Prob.jamProb_binomial_gap_upper_bound,
    ``BML.Prob.eventually_periodic, ``BML.Prob.torus_eventually_periodic,
    ``BML.Prob.eventuallyJammed_iff_jam_at_horizon,
    ``BML.Prob.jamProb_gap_upper_bound, ``BML.Prob.prob_gapCondition_le]
  let allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  for name in required do
    unless (env.find? name).any ConstantInfo.isTheorem do
      throwError "probability audit missing required theorem {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "probability audit rejected {name}: {ax}"
  liftIO <| IO.println s!"BML probability audit passed: {required.size} theorems; axioms within [propext, Quot.sound, Classical.choice]"
