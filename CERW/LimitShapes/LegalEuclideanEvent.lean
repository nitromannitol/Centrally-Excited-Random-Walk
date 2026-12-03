import CERW.LimitShapes.EuclideanEvent
import CERW.LimitShapes.Frozen.ContactPotential
import CERW.LimitShapes.Frozen.SeparatedBrackets

/-! Contact and separated brackets on one common event of the Euclidean walk. -/

universe u

open MeasureTheory Filter Topology Set
open LatticeProb (Site)
open CERW.Support.Norm.ContactEvent CERW.Support.Norm.Section5Localization

namespace CERW.LimitShapes

/-- The Euclidean common event restricted to legal paths has the same probability
bound. Its contact and bracket conclusions hold at every point of that event. -/
theorem contact_and_separated_brackets_on_legal_euclidean_event
    {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) (hεd : ε < 1 / (d : ℝ)) :
    let Ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ‖x‖
    let ξ : Site d → EuclideanSpace ℝ (Fin d) := fun x => CERW.unitDir (CERW.toSpace x)
    let ωd : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    let r : ℕ → ℝ := fun n => ((d + 1) * n / (2 * d * ε * ωd)) ^ ((1 : ℝ) / (d + 1))
    let e₁ : Site d := LatticeProb.unit ⟨0, by omega⟩
    let g : Site d → ℝ := CERW.latticeKernel d
    let σ : ℕ → ℝ := fun n =>
      if d = 2 then Real.sqrt (r n * Real.log (r n)) else Real.sqrt (r n)
    let m : ℕ → ℕ := fun n => ⌊r n ^ ((1 : ℝ) / 8)⌋₊
    let y : ℕ → ℕ → Site d := fun n i => ((i * ⌈r n ^ ((1 : ℝ) / 4)⌉₊ : ℕ) : ℤ) • e₁
    let f : ℕ → ℕ → Site d → ℝ := fun n i z =>
      if d = 2 then g (z - (y n i + (m n : ℤ) • e₁)) - g (z - y n i) else g (z - y n i)
    ∃ (K : EventConstants) (Cp c₀ C₀ Cb Cc : ℝ) (n₀ : ℕ),
      0 < K.cCo ∧ 0 < K.CCo ∧ 0 < K.CLoc ∧ 0 < K.CQuad ∧
      0 < K.CSquare ∧ 0 < K.CMart ∧ 0 < K.CCross ∧
      0 < Cp ∧ 0 < c₀ ∧ c₀ ≤ C₀ ∧ 0 < Cb ∧ 0 < Cc ∧ 2 ≤ n₀ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : ℕ → Ω → Site d), CERW.IsCERW μ ε X →
      MeasurableSet (legalSet X) ∧ μ (legalSet X)ᶜ = 0 ∧
      ∀ n : ℕ, n₀ ≤ n →
        let E := legalSet X ∩ section5Event Ψ ε ξ K X n
        μ Eᶜ = μ (section5Event Ψ ε ξ K X n)ᶜ ∧
        μ Eᶜ ≤ ENNReal.ofReal (Cp * (n : ℝ) ^ (-(10 : ℝ))) ∧
        ∀ ω ∈ E,
          (∀ y₀ : EuclideanSpace ℝ (Fin d), Ψ y₀ = CERW.normInnerRadius Ψ (X · ω) n →
            y₀ ∈ closure (CERW.cellSet (X · ω) n)ᶜ →
            CERW.normPotential d ε Ψ (CERW.cellSet (X · ω) n) y₀ ≤
              Cc * scale d Ψ ε n * contactRate d Ψ ε n) ∧
          (∀ i j : ℕ, 1 ≤ i → i ≤ m n → 1 ≤ j → j ≤ m n →
            let B := CERW.dynkinBracket (CERW.stepProb d ε) (f n i) (f n j) (X · ω) n / σ n ^ 2
            (i = j → c₀ ≤ B ∧ B ≤ C₀) ∧ (i ≠ j → |B| ≤ Cb * r n ^ (-(1 : ℝ) / 4))) := by
  intro Ψ ξ ωd r e₁ g σ m y f
  obtain ⟨K, hc, hCo, hLoc, hQuad, hSquare, hMart, hCross, Cp, hCp, np, hnp, hprob⟩ :=
    EuclideanEvent.exists_euclidean_event.{u} hd hε hεd 10 (by norm_num)
  obtain ⟨c₀, C₀, Cb, hc₀, hC₀, hCb, nb, hbr⟩ :=
    separated_brackets hd ε hε hεd K hc hCo.le hLoc.le hQuad.le hMart.le hCross
  have hnorm : CERW.IsNorm Ψ := CERW.Support.Norm.EuclideanCoarse.isNorm_euclidean
  have hell : ∀ i : Fin d, ε * Ψ (CERW.coordVec i) < 1 / (d : ℝ) := by
    intro i
    simpa only [Ψ, CERW.coordVec, PiLp.norm_single, norm_one, mul_one] using hεd
  obtain ⟨Cc, hCc, nc, _, hcontact⟩ :=
    contact_potential hd Ψ hnorm ε hε hell K hCo.le hLoc.le hMart.le
  have hξ : ∀ x : Site d, x ≠ 0 → CERW.IsSubgradient Ψ (CERW.toSpace x) (ξ x) := by
    intro x hx
    exact CERW.Support.Norm.EuclideanCoarse.isSubgradient_unitDir fun h =>
      hx (CERW.Support.Norm.EuclideanCoarse.eq_zero_of_toSpace_eq_zero h)
  have hξ0 : ξ 0 = 0 := CERW.Support.Norm.EuclideanCoarse.unitDir_toSpace_zero (d := d)
  refine ⟨K, Cp, c₀, C₀, Cb, Cc, max np (max nb nc),
    hc, hCo, hLoc, hQuad, hSquare, hMart, hCross, hCp, hc₀, hC₀, hCb, hCc,
    hnp.trans (le_max_left _ _), ?_⟩
  intro Ω _ μ _ X hX
  have hXd := (CERW.Support.Drift.isCERW_iff_isDriftCERW μ ε X).mp hX
  have hlegal := ae_legal_of_isDriftCERW hXd
  refine ⟨measurableSet_legalSet hX.measurable, ae_iff.mp hlegal, ?_⟩
  intro n hn
  have hnp' : np ≤ n := (le_max_left _ _).trans hn
  have hnb : nb ≤ n := (le_max_left nb nc).trans ((le_max_right np _).trans hn)
  have hnc : nc ≤ n := (le_max_right nb nc).trans ((le_max_right np _).trans hn)
  let E := section5Event Ψ ε ξ K X n
  have hEq : (legalSet X ∩ E)ᶜ =ᵐ[μ] Eᶜ := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hlegal] with ω hω
    simp [hω]
  refine ⟨measure_congr hEq, (measure_congr hEq).trans_le (hprob μ X hX n hnp'), ?_⟩
  intro ω hω
  exact ⟨hcontact ξ hξ hξ0 (X · ω) n hnc hω.1 hω.2,
    hbr ξ hξ hξ0 (X · ω) n hnb hω.1 hω.2⟩

end CERW.LimitShapes
