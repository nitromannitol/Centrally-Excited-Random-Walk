import LatticeProb.Prob.BernsteinMomentBounds.Freedman

/-!
# Freedman's time-uniform crossing bound

Freedman, *On Tail Probabilities for Martingales* (1975), Theorem 1.6,
bounds a crossing of the martingale at a time whose predictable quadratic
variation is below the prescribed level.

The conditional-expectation and bounded-stopping arguments adapt
Lattice-Probability at `4813e841be22ce80bb1ad2d24ba606a63eb98b8a`,
`LatticeProb/Prob/BernsteinMomentBounds/Freedman.lean` and
`LatticeProb/Prob/BernsteinMomentBounds/FreedmanEventwise.lean`.
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb (condExp_one_add_linear_quadratic condQvar condQvar_nonneg
  measurable_condQvar stronglyMeasurable_condQvar condQvar_succ)

namespace CERW.Generic.Martingale

section

open scoped BigOperators

/-- The sharp quadratic exponential majorant on `[-1, 1]` for a nonnegative
parameter. This is the elementary bound used in Freedman, *On Tail Probabilities
for Martingales* (1975), Lemma 1.3(a) and Theorem 1.6. -/
private theorem exp_mul_le_quadratic {t x : ℝ} (hparam : 0 ≤ t) (hx : |x| ≤ 1) :
    Real.exp (t * x) ≤ 1 + t * x + (Real.exp t - 1 - t) * x ^ 2 := by
  let f : ℝ → ℕ → ℝ := fun y n => y ^ n / (n.factorial : ℝ)
  have hs (y : ℝ) : Summable (f y) := NormedSpace.expSeries_div_summable y
  have he (y : ℝ) : (∑' n, f y n) = Real.exp y := by
    simpa only [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp y).tsum_eq
  have ht (y : ℝ) : (∑' n, f y (n + 2)) = Real.exp y - 1 - y := by
    have h := (hs y).sum_add_tsum_nat_add 2
    rw [he y] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      f, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h
    apply (eq_sub_iff_add_eq).2
    apply (eq_sub_iff_add_eq).2
    simpa only [add_comm, add_left_comm, add_assoc] using h
  have hpow (n : ℕ) : x ^ (n + 2) ≤ x ^ 2 := by
    have hxn : x ^ n ≤ 1 := (le_abs_self _).trans <|
      (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx)
    rw [pow_add]
    exact mul_le_of_le_one_left (sq_nonneg x) hxn
  have hterm (n : ℕ) : f (t * x) (n + 2) ≤ f t (n + 2) * x ^ 2 := by
    dsimp [f]
    rw [mul_pow]
    have h := mul_le_mul_of_nonneg_left (hpow n) (pow_nonneg hparam (n + 2))
    have hd : (0 : ℝ) ≤ ((n + 2).factorial : ℝ) := by positivity
    have := div_le_div_of_nonneg_right h hd
    convert this using 1; ring
  have htail := ((summable_nat_add_iff 2).2 (hs (t * x))).tsum_le_tsum hterm
    (((summable_nat_add_iff 2).2 (hs t)).mul_right (x ^ 2))
  rw [tsum_mul_right, ht, ht] at htail
  simpa only [add_comm, add_left_comm, add_assoc] using
    (sub_le_iff_le_add.mp (sub_le_iff_le_add.mp htail))

end

section

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- The sharp conditional exponential estimate for a bounded centred variable. -/
private theorem condExp_exp_le_sharp {m : MeasurableSpace Ω} (hm : m ≤ m0) [IsFiniteMeasure P]
    {X : Ω → ℝ} (hX : Measurable[m0] X) (hb : ∀ᵐ ω ∂P, |X ω| ≤ 1)
    (hmean : P[X | m] =ᵐ[P] 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    P[fun ω => Real.exp (lam * X ω) | m] ≤ᵐ[P] fun ω =>
      Real.exp ((Real.exp lam - 1 - lam) * (P[fun ω => X ω ^ 2 | m]) ω) := by
  let C : ℝ := Real.exp lam - 1 - lam
  have hXint : Integrable X P := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hX.aestronglyMeasurable ?_
    filter_upwards [hb] with ω hω
    simpa only [Real.norm_eq_abs] using hω
  have hX2int : Integrable (fun ω => X ω ^ 2) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hX.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [one_pow] using (sq_le_sq' (abs_le.mp hω).1 (abs_le.mp hω).2)
  have hexpint : Integrable (fun ω => Real.exp (lam * X ω)) P := by
    refine Integrable.mono' (integrable_const (Real.exp lam))
      (Real.measurable_exp.comp (hX.const_mul lam)).aestronglyMeasurable ?_
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_le.mp hω).2 hlam
  have hpolyint : Integrable (fun ω => 1 + (lam * X ω + C * X ω ^ 2)) P :=
    (integrable_const (1 : ℝ)).add ((hXint.const_mul lam).add (hX2int.const_mul C))
  have hpt : ∀ᵐ ω ∂P, Real.exp (lam * X ω) ≤ 1 + (lam * X ω + C * X ω ^ 2) := by
    filter_upwards [hb] with ω hω
    simpa only [C, add_assoc] using exp_mul_le_quadratic hlam hω
  have h1 := condExp_mono (m := m) hexpint hpolyint hpt
  have h2 := condExp_one_add_linear_quadratic hm hXint hX2int hmean lam C
  filter_upwards [h1, h2] with ω e1 e2
  calc P[fun ω => Real.exp (lam * X ω) | m] ω
      ≤ P[fun ω => 1 + (lam * X ω + C * X ω ^ 2) | m] ω := e1
    _ = 1 + C * (P[fun ω => X ω ^ 2 | m]) ω := e2
    _ ≤ Real.exp (C * (P[fun ω => X ω ^ 2 | m]) ω) := by
      simpa only [add_comm] using Real.add_one_le_exp (C * (P[fun ω => X ω ^ 2 | m]) ω)

end

section

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- Let `M` be a real martingale on a finite measure space, starting at zero, whose
increments have absolute value at most one almost everywhere simultaneously. For
`λ ≥ 0`, put `C = exp λ - 1 - λ` and
`Z k = exp (λ * M k - C * condQvar P ℱ M k)`. Then `Z k` is integrable and
`P[Z (k + 1) | ℱ k] ≤ Z k` almost everywhere. -/
private theorem condExp_exp_sub_condQvar_le_sharp {ℱ : Filtration ℕ m0} [IsFiniteMeasure P]
    {M : ℕ → Ω → ℝ} (hmart : Martingale M ℱ P) (hM0 : ∀ ω, M 0 ω = 0)
    (hinc : ∀ᵐ ω ∂P, ∀ k, |M (k + 1) ω - M k ω| ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    Integrable (fun ω => Real.exp (lam * M k ω -
        (Real.exp lam - 1 - lam) * condQvar P ℱ M k ω)) P ∧
    P[fun ω => Real.exp (lam * M (k + 1) ω -
        (Real.exp lam - 1 - lam) * condQvar P ℱ M (k + 1) ω) | ℱ k]
      ≤ᵐ[P] fun ω => Real.exp (lam * M k ω -
        (Real.exp lam - 1 - lam) * condQvar P ℱ M k ω) := by
  set c : ℝ := Real.exp lam - 1 - lam with hcdef
  have hcnn : 0 ≤ c := by
    rw [hcdef]
    apply sub_nonneg.mpr
    exact (le_sub_iff_add_le).2 (Real.add_one_le_exp lam)
  have hMmeas : ∀ j, Measurable[m0] (M j) := fun j =>
    ((hmart.stronglyMeasurable j).mono (ℱ.le j)).measurable
  have hMb : ∀ j, ∀ᵐ ω ∂P, |M j ω| ≤ (j : ℝ) := by
    intro j
    induction j with
    | zero =>
      filter_upwards with ω
      simp only [hM0, abs_zero, Nat.cast_zero, le_refl]
    | succ j ih =>
      filter_upwards [ih, hinc] with ω hj hi
      have ht := abs_add_le (M (j + 1) ω - M j ω) (M j ω)
      have he : M (j + 1) ω - M j ω + M j ω = M (j + 1) ω := by ring
      rw [he] at ht
      have hb := hi j
      simp only [Nat.cast_succ]
      linarith
  have hZmeas : ∀ j, Measurable[m0]
      (fun ω => Real.exp (lam * M j ω - c * condQvar P ℱ M j ω)) := fun j =>
    Real.measurable_exp.comp (((hMmeas j).const_mul lam).sub
      ((measurable_condQvar P ℱ M j).const_mul c))
  have hZint : ∀ j, Integrable
      (fun ω => Real.exp (lam * M j ω - c * condQvar P ℱ M j ω)) P := by
    intro j
    refine Integrable.mono' (integrable_const (Real.exp (lam * (j : ℝ))))
      (hZmeas j).aestronglyMeasurable ?_
    filter_upwards [condQvar_nonneg P ℱ M j, hMb j] with ω hω hb
    simp only [Pi.zero_apply] at hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have h1 : M j ω ≤ (j : ℝ) := (abs_le.mp hb).2
    have h2 : 0 ≤ c * condQvar P ℱ M j ω := mul_nonneg hcnn hω
    exact (sub_le_self _ h2).trans (mul_le_mul_of_nonneg_left h1 hlam)
  constructor
  · exact hZint k
  set X : Ω → ℝ := fun ω => M (k + 1) ω - M k ω with hXdef
  have hXmeas : Measurable[m0] X := (hMmeas (k + 1)).sub (hMmeas k)
  have hXb : ∀ᵐ ω ∂P, |X ω| ≤ 1 := by
    filter_upwards [hinc] with ω hω
    exact hω k
  have hXmean : P[X | ℱ k] =ᵐ[P] 0 := by
    have h3 := condExp_sub (μ := P) (hmart.integrable (k + 1)) (hmart.integrable k) (ℱ k)
    have h1 : P[M (k + 1) | ℱ k] =ᵐ[P] M k := hmart.condExp_ae_eq (Nat.le_succ k)
    have h2 : P[M k | ℱ k] = M k :=
      condExp_of_stronglyMeasurable (ℱ.le k) (hmart.stronglyMeasurable k)
        (hmart.integrable k)
    filter_upwards [h3, h1] with ω e3 e1
    show P[M (k + 1) - M k | ℱ k] ω = 0
    rw [e3]
    simp only [Pi.sub_apply]
    rw [e1, h2, sub_self]
  have hcond := condExp_exp_le_sharp (ℱ.le k) hXmeas hXb hXmean hlam
  rw [← hcdef] at hcond
  set g : Ω → ℝ := fun ω => Real.exp (lam * M k ω - c * condQvar P ℱ M (k + 1) ω)
    with hgdef
  have hgSM : StronglyMeasurable[ℱ k] g := by
    refine Measurable.stronglyMeasurable ?_
    exact Real.measurable_exp.comp
      (((hmart.stronglyMeasurable k).measurable.const_mul lam).sub
        ((stronglyMeasurable_condQvar P ℱ M (k + 1) k le_rfl).measurable.const_mul c))
  have hEmeas : Measurable[m0] fun ω => Real.exp (lam * X ω) :=
    Real.measurable_exp.comp (hXmeas.const_mul lam)
  have hEint : Integrable (fun ω => Real.exp (lam * X ω)) P := by
    refine Integrable.mono' (integrable_const (Real.exp lam))
      hEmeas.aestronglyMeasurable ?_
    filter_upwards [hXb] with ω hb
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hlam
  have hprodeq : (fun ω => Real.exp (lam * M (k + 1) ω - c * condQvar P ℱ M (k + 1) ω))
      = g * fun ω => Real.exp (lam * X ω) := by
    funext ω
    show Real.exp _ = Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    congr 1
    rw [hXdef]
    clear_value c
    ring
  have hprodint : Integrable (g * fun ω => Real.exp (lam * X ω)) P := by
    rw [← hprodeq]; exact hZint (k + 1)
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ k) hgSM hprodint hEint
  rw [hprodeq]
  filter_upwards [hpull, hcond] with ω e1 e2
  rw [e1]
  simp only [Pi.mul_apply]
  calc g ω * P[fun ω => Real.exp (lam * X ω) | ℱ k] ω
      ≤ g ω * Real.exp (c * P[fun ω => X ω ^ 2 | ℱ k] ω) :=
        mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le
    _ = Real.exp (lam * M k ω - c * condQvar P ℱ M k ω) := by
        rw [hgdef, ← Real.exp_add, condQvar_succ]
        congr 1
        clear_value c
        ring

end

section

/-- Optimization of the exponential bound in Freedman (1975), Theorem 1.6. -/
private theorem freedman_bennett_exp_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let lam := Real.log ((a + b) / b)
    Real.exp (-(lam * a) + (Real.exp lam - 1 - lam) * b) =
      (b / (a + b)) ^ (a + b) * Real.exp a := by
  have hab : 0 < a + b := add_pos ha hb
  have hratio : 0 < (a + b) / b := div_pos hab hb
  dsimp only
  rw [Real.exp_log hratio, Real.rpow_def_of_pos (div_pos hb hab), ← Real.exp_add]
  congr 1
  rw [Real.log_div hb.ne' hab.ne', Real.log_div hab.ne' hb.ne']
  field_simp
  ring

/-- The elementary exponential upper bound on Freedman's Bennett factor. -/
private theorem freedman_bennett_le_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b / (a + b)) ^ (a + b) * Real.exp a ≤
      Real.exp (-(a ^ 2 / (2 * (a + b)))) := by
  let f : ℝ → ℝ := fun y => (1 + y) * Real.log (1 + y) - y - y ^ 2 / (2 * (1 + y))
  have hf (y : ℝ) (hy : 0 ≤ y) : HasDerivAt f
      (Real.log (1 + y) - y * (2 + y) / (2 * (1 + y) ^ 2)) y := by
    have hpos : 0 < 1 + y := by linarith
    have hy' := hasDerivAt_id y
    have hz : HasDerivAt (fun x : ℝ => 1 + x) 1 y := hasDerivAt_const y 1 |>.add hy'
      |>.congr_deriv (zero_add 1)
    have hsq := hy'.pow 2
    have hden : HasDerivAt (fun x : ℝ => 2 * (1 + x)) 2 y := by
      simpa only [mul_one] using hz.const_mul 2
    convert ((hz.mul (hz.log hpos.ne')).sub hy').sub (hsq.div hden (by positivity)) using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
      change _ = _ + _ - _ - (2 * y * (2 * (1 + y)) - y ^ 2 * 2) / (2 * (1 + y)) ^ 2
      field_simp
      ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro y hy
      exact (hf y (Set.mem_Ici.mp hy)).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : 0 < y := by simpa only [interior_Ici, Set.mem_Ioi] using hy
      exact (hf y hy'.le).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : 0 < y := by simpa only [interior_Ici, Set.mem_Ioi] using hy
      rw [(hf y hy'.le).deriv]
      have hpos : 0 < 1 + y := by linarith
      have hlog : y / (1 + y) ≤ Real.log (1 + y) := by
        have h := Real.one_sub_inv_le_log_of_pos hpos
        convert h using 1
        field_simp
        ring
      have hratio : y * (2 + y) / (2 * (1 + y) ^ 2) ≤ y / (1 + y) := by
        apply (div_le_div_iff₀ (by positivity) hpos).2
        have hlinear : 2 + y ≤ 2 * (1 + y) := by linarith
        calc y * (2 + y) * (1 + y) ≤ y * (2 * (1 + y)) * (1 + y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlinear hy'.le) hpos.le
        _ = y * (2 * (1 + y) ^ 2) := by ring
      exact sub_nonneg.mpr (hratio.trans hlog)
  have hy : 0 ≤ a / b := (div_pos ha hb).le
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h
  have hab : 0 < a + b := add_pos ha hb
  have hbase : 0 < b / (a + b) := div_pos hb hab
  have hsum : 1 + a / b = (a + b) / b := by
    field_simp
    ring
  dsimp [f] at h
  rw [hsum] at h
  have hscaled := mul_nonneg hb.le h
  have hrewrite : b * ((a + b) / b * Real.log ((a + b) / b) - a / b -
      (a / b) ^ 2 / (2 * ((a + b) / b))) =
      (a + b) * Real.log ((a + b) / b) - a - a ^ 2 / (2 * (a + b)) := by
    field_simp
  rw [hrewrite] at hscaled
  rw [Real.rpow_def_of_pos hbase, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div hab.ne' hb.ne'] at hscaled
  rw [Real.log_div hb.ne' hab.ne']
  linarith

end

section

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/- The next three bounded stopping lemmas use the proofs in
   `LatticeProb/Prob/BernsteinMomentBounds/FreedmanEventwise.lean` at the revision above. -/

/-- A supermartingale loses no expectation on an event known before a bounded stopping time. -/
private theorem setIntegral_stoppedValue_le {ℱ : Filtration ℕ m0} [IsFiniteMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ : Supermartingale Z ℱ P) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) {j k : ℕ} (hτj : ∀ ω, (j : WithTop ℕ) ≤ τ ω)
    (hτk : ∀ ω, τ ω ≤ k) {B : Set Ω} (hB : MeasurableSet[ℱ j] B) :
    ∫ ω in B, stoppedValue Z τ ω ∂P ≤ ∫ ω in B, Z j ω ∂P := by
  classical
  let σ : Ω → WithTop ℕ := B.piecewise τ (fun _ => j)
  have hσ : IsStoppingTime ℱ σ :=
    hτ.piecewise_of_le (isStoppingTime_const ℱ j) hτj (fun _ => le_rfl) hB
  have hσj : (fun _ : Ω => (j : WithTop ℕ)) ≤ σ := by
    intro ω
    dsimp [σ, Set.piecewise]
    split_ifs with hω
    · exact hτj ω
    · rfl
  have hσk : ∀ ω, σ ω ≤ k := by
    intro ω
    dsimp [σ, Set.piecewise]
    split_ifs with hω
    · exact hτk ω
    · exact (hτj ω).trans (hτk ω)
  have hopt := hZ.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ j) hσ hσj hσk
  have hwhole : (∫ ω, stoppedValue Z σ ω ∂P) ≤ ∫ ω, Z j ω ∂P := by
    have hneg : stoppedValue (-Z) σ = -stoppedValue Z σ := rfl
    rw [stoppedValue_const, hneg] at hopt
    change (∫ ω, -Z j ω ∂P) ≤ ∫ ω, -stoppedValue Z σ ω ∂P at hopt
    rw [integral_neg, integral_neg, neg_le_neg_iff] at hopt
    exact hopt
  have hstop : stoppedValue Z σ = B.piecewise (stoppedValue Z τ) (Z j) := by
    funext ω
    by_cases hω : ω ∈ B
    · have he : σ ω = τ ω := by simp [σ, hω]
      simp only [Set.piecewise_eq_of_mem B _ _ hω, stoppedValue, he]
    · have he : σ ω = (j : WithTop ℕ) := by simp [σ, hω]
      rw [Set.piecewise_eq_of_notMem B _ _ hω]
      change Z (σ ω).untopA ω = Z j ω
      rw [he]
      rfl
  have hτint : Integrable (stoppedValue Z τ) P :=
    integrable_stoppedValue ℕ hτ hZ.integrable hτk
  rw [hstop, integral_piecewise (ℱ.le j _ hB) hτint.integrableOn
    (hZ.integrable j).integrableOn] at hwhole
  rw [← integral_add_compl (ℱ.le j _ hB) (hZ.integrable j)] at hwhole
  linarith

/-- The predictable quadratic variation is almost surely nondecreasing. -/
private theorem condQvar_monotone_ae (P : Measure Ω) (ℱ : Filtration ℕ m0)
    (M : ℕ → Ω → ℝ) : ∀ᵐ ω ∂P, Monotone (fun k => condQvar P ℱ M k ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ i : ℕ,
      0 ≤ (P[fun ω' => (M (i + 1) ω' - M i ω') ^ 2 | ℱ i]) ω := by
    refine ae_all_iff.mpr fun i => ?_
    have h := condExp_nonneg (μ := P) (m := ℱ i)
      (f := fun ω' => (M (i + 1) ω' - M i ω') ^ 2)
      (Filter.Eventually.of_forall fun ω => sq_nonneg _)
    filter_upwards [h] with ω hω
    simpa using hω
  filter_upwards [hall] with ω hω
  intro j k hjk
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) fun i _ _ => hω i


/-- An eventwise stopped-value lower bound yields a probability bound. -/
private theorem measureReal_le_of_stoppedValue {ℱ : Filtration ℕ m0} [IsFiniteMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ : Supermartingale Z ℱ P) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) {j k : ℕ} (hτj : ∀ ω, (j : WithTop ℕ) ≤ τ ω)
    (hτk : ∀ ω, τ ω ≤ k) {B C : Set Ω} (hB : MeasurableSet[ℱ j] B)
    (hC : MeasurableSet C) (hCB : C ⊆ B) {c : ℝ}
    (hpos : ∀ i ω, 0 ≤ Z i ω) (hZ0 : ∀ ω, Z j ω = 1)
    (hbound : ∀ᵐ ω ∂P, ω ∈ C → c ≤ stoppedValue Z τ ω) :
    c * P.real C ≤ P.real B := by
  have hτint : Integrable (stoppedValue Z τ) P :=
    integrable_stoppedValue ℕ hτ hZ.integrable hτk
  have hnonneg : 0 ≤ᵐ[P] stoppedValue Z τ :=
    Filter.Eventually.of_forall fun ω => hpos _ ω
  calc
    c * P.real C = ∫ _ in C, c ∂P := by simp [measureReal_def, mul_comm]
    _ ≤ ∫ ω in C, stoppedValue Z τ ω ∂P :=
      setIntegral_mono_on_ae (integrableOn_const (measure_ne_top _ _))
        hτint.integrableOn hC hbound
    _ ≤ ∫ ω in B, stoppedValue Z τ ω ∂P :=
      setIntegral_mono_set hτint.integrableOn (ae_restrict_of_ae hnonneg)
        (Filter.Eventually.of_forall hCB)
    _ ≤ ∫ ω in B, Z j ω ∂P := setIntegral_stoppedValue_le hZ hτ hτj hτk hB
    _ = P.real B := by simp [hZ0, measureReal_def]

/-- At the first crossing before the horizon the bracket is no greater than
its value at any later witness to the crossing with small bracket. -/
private theorem measure_crossing_le_exp_of_supermartingale_finite
    {ℱ : Filtration ℕ m0} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) (hM0 : ∀ ω, M 0 ω = 0)
    (n : ℕ) (a b : ℝ) {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (hZ : Supermartingale (fun i ω => Real.exp (lam * M (min i n) ω -
      c * LatticeProb.condQvar P ℱ M (min i n) ω)) ℱ P) :
    P {ω | ∃ i ≤ n, a ≤ M i ω ∧ LatticeProb.condQvar P ℱ M i ω ≤ b} ≤
      ENNReal.ofReal (Real.exp (-lam * a + c * b)) := by
  let Z : ℕ → Ω → ℝ := fun i ω =>
    Real.exp (lam * M (min i n) ω - c * LatticeProb.condQvar P ℱ M (min i n) ω)
  let τ : Ω → WithTop ℕ := fun ω => (hittingBtwn M (Set.Ici a) 0 n ω : ℕ)
  let C : Set Ω := {ω | ∃ i ≤ n, a ≤ M i ω ∧ LatticeProb.condQvar P ℱ M i ω ≤ b}
  have hτ : IsStoppingTime ℱ τ :=
    hM.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hτn (ω : Ω) : τ ω ≤ n := by
    change (↑(hittingBtwn M (Set.Ici a) 0 n ω) : WithTop ℕ) ≤ n
    exact_mod_cast (hittingBtwn_le (u := M) (s := Set.Ici a) (n := 0) ω)
  have hC : MeasurableSet C := by
    have heq : C = ⋃ i, ⋃ (_ : i ≤ n),
        {ω | a ≤ M i ω} ∩ {ω | LatticeProb.condQvar P ℱ M i ω ≤ b} := by
      ext ω
      simp [C, and_left_comm]
    rw [heq]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      (measurableSet_le measurable_const ((hM i).mono (ℱ.le i)).measurable).inter
      (measurableSet_le (LatticeProb.measurable_condQvar P ℱ M i) measurable_const)
  have hbound : ∀ᵐ ω ∂P, ω ∈ C →
      Real.exp (lam * a - c * b) ≤ stoppedValue Z τ ω := by
    filter_upwards [condQvar_monotone_ae P ℱ M] with ω hmono hω
    obtain ⟨i, hi, hai, hbi⟩ := hω
    have hfirst : hittingBtwn M (Set.Ici a) 0 n ω ≤ i :=
      hittingBtwn_le_of_mem (Nat.zero_le i) hi hai
    have haτ : a ≤ M (hittingBtwn M (Set.Ici a) 0 n ω) ω :=
      hittingBtwn_mem_set ⟨i, ⟨Nat.zero_le i, hi⟩, hai⟩
    have hbτ : LatticeProb.condQvar P ℱ M (hittingBtwn M (Set.Ici a) 0 n ω) ω ≤ b :=
      (hmono hfirst).trans hbi
    change Real.exp (lam * a - c * b) ≤
      Z (hittingBtwn M (Set.Ici a) 0 n ω) ω
    simp only [Z, min_eq_left (hfirst.trans hi)]
    exact Real.exp_le_exp.mpr
      (sub_le_sub (mul_le_mul_of_nonneg_left haτ hlam) (mul_le_mul_of_nonneg_left hbτ hc))
  have hprob : Real.exp (lam * a - c * b) * P.real C ≤ 1 := by
    simpa using measureReal_le_of_stoppedValue (Z := Z) hZ hτ
      (fun _ => bot_le) hτn (B := Set.univ) MeasurableSet.univ hC (Set.subset_univ _)
      (fun _ _ => (Real.exp_pos _).le)
      (by intro ω; simp [Z, hM0, LatticeProb.condQvar]) hbound
  have hcancel : Real.exp (-lam * a + c * b) * Real.exp (lam * a - c * b) = 1 := by
    rw [← Real.exp_add, show -lam * a + c * b + (lam * a - c * b) = 0 by ring,
      Real.exp_zero]
  have hreal := mul_le_mul_of_nonneg_left hprob (Real.exp_pos (-lam * a + c * b)).le
  rw [← mul_assoc, hcancel, one_mul, mul_one] at hreal
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).2 hreal

/-- The finite horizon estimates bound the event of a crossing at any time
with its actual bracket still at most `b`. -/
private theorem measure_crossing_le_exp_of_supermartingale
    {ℱ : Filtration ℕ m0} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℝ} (hM : StronglyAdapted ℱ M) (hM0 : ∀ ω, M 0 ω = 0)
    (a b : ℝ) {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (hZ : ∀ n : ℕ, Supermartingale (fun i ω => Real.exp (lam * M (min i n) ω -
      c * LatticeProb.condQvar P ℱ M (min i n) ω)) ℱ P) :
    P {ω | ∃ i, a ≤ M i ω ∧ LatticeProb.condQvar P ℱ M i ω ≤ b} ≤
      ENNReal.ofReal (Real.exp (-lam * a + c * b)) := by
  let C : ℕ → Set Ω := fun n =>
    {ω | ∃ i ≤ n, a ≤ M i ω ∧ LatticeProb.condQvar P ℱ M i ω ≤ b}
  have hmono : Monotone C := by
    intro n m hnm ω hω
    obtain ⟨i, hi, hai, hbi⟩ := hω
    exact ⟨i, hi.trans hnm, hai, hbi⟩
  have heq : {ω | ∃ i, a ≤ M i ω ∧ LatticeProb.condQvar P ℱ M i ω ≤ b} = ⋃ n, C n := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hai, hbi⟩
      exact ⟨i, i, le_rfl, hai, hbi⟩
    · rintro ⟨n, i, _, hai, hbi⟩
      exact ⟨i, hai, hbi⟩
  rw [heq, hmono.measure_iUnion]
  exact iSup_le fun n =>
    measure_crossing_le_exp_of_supermartingale_finite hM hM0 n a b hlam hc (hZ n)

end

section

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- The sharp exponential process stopped at a deterministic horizon is a supermartingale. -/
private theorem supermartingale_exp_sub_condQvar_sharp {ℱ : Filtration ℕ m0} [IsFiniteMeasure P]
    {M : ℕ → Ω → ℝ} (hmart : Martingale M ℱ P) (hM0 : ∀ ω, M 0 ω = 0)
    (hinc : ∀ᵐ ω ∂P, ∀ k, |M (k + 1) ω - M k ω| ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    Supermartingale (fun i ω => Real.exp (lam * M (min i n) ω -
      (Real.exp lam - 1 - lam) * condQvar P ℱ M (min i n) ω)) ℱ P := by
  let c : ℝ := Real.exp lam - 1 - lam
  let Z : ℕ → Ω → ℝ := fun i ω =>
    Real.exp (lam * M (min i n) ω - c * condQvar P ℱ M (min i n) ω)
  have hZsm : StronglyAdapted ℱ Z := by
    intro i
    apply Measurable.stronglyMeasurable
    exact Real.measurable_exp.comp
      ((((hmart.stronglyMeasurable (min i n)).mono (ℱ.mono (min_le_left _ _))).measurable.const_mul lam).sub
        (((stronglyMeasurable_condQvar P ℱ M (min i n) i
          (le_trans (min_le_left _ _) (Nat.le_succ i))).measurable).const_mul c))
  have hZint : ∀ i, Integrable (Z i) P := by
    intro i
    exact (condExp_exp_sub_condQvar_le_sharp hmart hM0 hinc hlam (min i n)).1
  change Supermartingale Z ℱ P
  refine supermartingale_nat hZsm hZint ?_
  intro i
  by_cases hi : i < n
  · have hi' : i + 1 ≤ n := hi
    simpa only [Z, c, min_eq_left (le_of_lt hi), min_eq_left hi'] using
      (condExp_exp_sub_condQvar_le_sharp hmart hM0 hinc hlam i).2
  · have hn : n ≤ i := Nat.le_of_not_gt hi
    have hn' : n ≤ i + 1 := hn.trans (Nat.le_succ i)
    have heq : Z (i + 1) = Z i := by
      simp only [Z, min_eq_right hn, min_eq_right hn']
    rw [heq, condExp_of_stronglyMeasurable (ℱ.le i) (hZsm i) (hZint i)]

/-- Freedman's time-uniform bound with the predictable quadratic variation at the witness time. -/
theorem measure_crossing_le_freedman {ℱ : Filtration ℕ m0} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℝ} (hmart : Martingale M ℱ P) (hM0 : ∀ ω, M 0 ω = 0)
    (hinc : ∀ᵐ ω ∂P, ∀ k, |M (k + 1) ω - M k ω| ≤ 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    P {ω | ∃ i, a ≤ M i ω ∧ condQvar P ℱ M i ω ≤ b} ≤
        ENNReal.ofReal ((b / (a + b)) ^ (a + b) * Real.exp a) ∧
      ENNReal.ofReal ((b / (a + b)) ^ (a + b) * Real.exp a) ≤
        ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * (a + b))))) := by
  let lam : ℝ := Real.log ((a + b) / b)
  have hlam : 0 ≤ lam := by
    dsimp only [lam]
    apply Real.log_nonneg
    exact (le_div_iff₀ hb).2 (by linarith)
  have hc : 0 ≤ Real.exp lam - 1 - lam := by
    apply sub_nonneg.mpr
    exact (le_sub_iff_add_le).2 (Real.add_one_le_exp lam)
  have hcross := measure_crossing_le_exp_of_supermartingale
    hmart.stronglyAdapted hM0 a b hlam hc
    (fun n => supermartingale_exp_sub_condQvar_sharp hmart hM0 hinc hlam n)
  constructor
  · have heq : Real.exp (-lam * a + (Real.exp lam - 1 - lam) * b) =
        (b / (a + b)) ^ (a + b) * Real.exp a := by
      simpa only [lam, neg_mul] using freedman_bennett_exp_eq ha hb
    rw [heq] at hcross
    exact hcross
  · exact ENNReal.ofReal_le_ofReal (freedman_bennett_le_exp ha hb)

end

end CERW.Generic.Martingale
