import CERW.LimitShapes.Frozen.SharpRadiiLil
import CERW.LimitShapes.Frozen.SharpWidth
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Planar sharp radius and width lower bounds as extended-real limit superiors -/

open Filter MeasureTheory
open scoped Topology

namespace CERW.LimitShapes

/-- Frequent lower bounds at every positive tolerance give the extended-real
lower limit-superior bound for the normalized sequence. -/
private theorem le_limsup_div_of_frequently_mul_le {u a : ℕ → ℝ} {c : ℝ}
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hu : ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop, (c - δ) * a n ≤ u n) :
    (c : EReal) ≤ limsup (fun n => ((u n / a n : ℝ) : EReal)) atTop := by
  apply le_of_not_gt
  intro hlt
  obtain ⟨t, ht, htc⟩ := EReal.exists_between_coe_real hlt
  have hδ : 0 < c - t := sub_pos.mpr (EReal.coe_lt_coe_iff.mp htc)
  have hf : ∃ᶠ n in atTop, (t : EReal) ≤ ((u n / a n : ℝ) : EReal) := by
    refine ((hu (c - t) hδ).and_eventually ha).mono ?_
    intro n hn
    apply EReal.coe_le_coe_iff.mpr
    apply (le_div_iff₀ hn.2).mpr
    simpa only [sub_sub_cancel] using hn.1
  exact ht.not_ge (le_limsup_of_frequently_le hf)

/-- The common denominator in the planar radius and width LIL is eventually positive. -/
private theorem eventually_pos_radius_lil_scale {d : ℕ} (hd : 0 < d) {ε : ℝ}
    (hε : 0 < ε) :
    let r : ℕ → ℝ := fun n =>
      ((d + 1) * n / (2 * d * ε * CERW.unitBallVolume d)) ^ ((1 : ℝ) / (d + 1))
    ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt (r n * Real.log (Real.log n)) := by
  dsimp only
  have hωd := CERW.unitBallVolume_pos d
  have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlog.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  exact Real.sqrt_pos.2 (mul_pos (by positivity) hn)

/-- The two lower bounds in `thm:sharp`, part (ii), with the normalized
Euclidean radii and the original almost-sure event. -/
theorem sharp_radii_lil_limsup {d : ℕ} (hd : d = 2) :
    let ωd : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    ∀ ε : ℝ, 0 < ε → ε < 1 / (d : ℝ) →
    let r : ℕ → ℝ := fun n => ((d + 1) * n / (2 * d * ε * ωd)) ^ ((1 : ℝ) / (d + 1))
    let a : ℕ → ℝ := fun n => Real.sqrt (r n * Real.log (Real.log n))
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → LatticeProb.Site d), CERW.IsCERW μ ε X →
      ∀ᵐ ω ∂μ,
        ((1 / Real.sqrt (10 * Real.pi * ε) : ℝ) : EReal) ≤
          limsup (fun n => (((r n - CERW.innerRadius (X · ω) n) / a n : ℝ) : EReal)) atTop ∧
        ((1 / Real.sqrt (10 * Real.pi * ε) : ℝ) : EReal) ≤
          limsup (fun n => (((CERW.maxRadius (X · ω) n - r n) / a n : ℝ) : EReal)) atTop := by
  dsimp only
  intro ε hε hεd Ω _ μ _ X hX
  let ωd : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  let r (n : ℕ) : ℝ := ((d + 1) * n / (2 * d * ε * ωd)) ^ ((1 : ℝ) / (d + 1))
  let a (n : ℕ) : ℝ := Real.sqrt (r n * Real.log (Real.log n))
  have ha : ∀ᶠ n : ℕ in atTop, 0 < a n :=
    eventually_pos_radius_lil_scale (by omega : 0 < d) hε
  filter_upwards [CERW.LimitShapes.sharp_radii_lil hd ε hε hεd μ X hX] with ω hω
  exact ⟨le_limsup_div_of_frequently_mul_le ha (fun δ hδ => (hω δ hδ).1),
    le_limsup_div_of_frequently_mul_le ha (fun δ hδ => (hω δ hδ).2)⟩

/-- The almost-sure lower bound in `thm:sharp`, part (iv)(b), with the normalized
difference of the exact outer and inner Euclidean radii. -/
theorem sharp_width_lil_limsup {d : ℕ} (hd : d = 2) :
    let ωd : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    ∀ ε : ℝ, 0 < ε → ε < 1 / (d : ℝ) →
    let r : ℕ → ℝ := fun n => ((d + 1) * n / (2 * d * ε * ωd)) ^ ((1 : ℝ) / (d + 1))
    let a : ℕ → ℝ := fun n => Real.sqrt (r n * Real.log (Real.log n))
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → LatticeProb.Site d), CERW.IsCERW μ ε X →
      ∀ᵐ ω ∂μ, ((Real.sqrt (Real.pi / (3 * ε)) : ℝ) : EReal) ≤
        limsup (fun n =>
          (((CERW.maxRadius (X · ω) n - CERW.innerRadius (X · ω) n) / a n : ℝ) : EReal))
          atTop := by
  dsimp only
  intro ε hε hεd Ω _ μ _ X hX
  have ha := eventually_pos_radius_lil_scale (by omega : 0 < d) hε
  filter_upwards [(CERW.LimitShapes.sharp_width hd ε hε hεd).2.1 μ X hX] with ω hω
  exact le_limsup_div_of_frequently_mul_le ha hω

end CERW.LimitShapes
