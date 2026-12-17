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
    ``BML.Prob.sum_weight_mul_pow_eastCount, ``BML.Prob.prob_eastCount_ge,
    ``BML.Prob.speciesCount_eq_card, ``BML.Prob.prob_speciesCount_east_ge,
    ``BML.Prob.prob_speciesCount_east_ge_thin, ``BML.Prob.thin_upper_bound_chernoff,
    ``BML.Prob.Renewal.wsum_eq, ``BML.Prob.Renewal.wsum_split, ``BML.Prob.Renewal.Φ_rec,
    ``BML.Prob.Renewal.D_rec, ``BML.Prob.Renewal.C_succ, ``BML.Prob.Renewal.plugWeight_mul_D,
    ``BML.Prob.Renewal.cyc_iff_linE, ``BML.Prob.Renewal.sum_cyc, ``BML.Prob.Renewal.sum_cyc_renewal,
    ``BML.Prob.plug_and_jam_iff_cyc, ``BML.Prob.thinC_succ, ``BML.Prob.prob_plug_and_jam,
    ``BML.Prob.thin_exact_sandwich,
    ``BML.Prob.prob_forall_dep, ``BML.Prob.prob_eq_sum_fibers, ``BML.Prob.prob_east_card_eq,
    ``BML.Prob.prob_east_count_ge, ``BML.Prob.jamProb_binomial_gap_upper_bound,
    ``BML.Prob.eventually_periodic, ``BML.Prob.torus_eventually_periodic,
    ``BML.Prob.eventuallyJammed_iff_jam_at_horizon,
    ``BML.Prob.jamProb_gap_upper_bound, ``BML.Prob.prob_gapCondition_le,
    ``BML.Prob.renewal_mul_pow_le, ``BML.Prob.renewal_sum_le, ``BML.Prob.gapJamProb_le,
    ``BML.Prob.not_gapJams_loneUp, ``BML.Prob.gapJamProb_one_le, ``BML.Prob.one_lt_decayZ,
    ``BML.Prob.decay_weights_le, ``BML.Prob.thin_decay, ``BML.Prob.thin_jamProb_tendsto_zero,
    ``BML.Prob.eastCountIn_eq_sum, ``BML.Prob.gapCondition_iff_gaps, ``BML.Prob.gapCondition_iff_cyc,
    ``BML.Prob.gapCondC_succ, ``BML.Prob.prob_gapCondition, ``BML.Prob.jamProb_le_upper,
    ``BML.Prob.prob_transpose, ``BML.Prob.prob_northHalf, ``BML.Prob.jamProb_two_transpose,
    ``BML.Prob.thin_jamProb_tendsto_zero', ``BML.Prob.thin_decay']
  let allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  for name in required do
    unless (env.find? name).any ConstantInfo.isTheorem do
      throwError "probability audit missing required theorem {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "probability audit rejected {name}: {ax}"
  liftIO <| IO.println s!"BML probability audit passed: {required.size} theorems; axioms within [propext, Quot.sound, Classical.choice]"
