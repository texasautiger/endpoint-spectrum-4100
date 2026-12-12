import TimeScales.SelfAdjoint.Eigenvalue.Basic

/-! # The characteristic limit in Bohner and Peterson, Theorem 4.100
We use the same normalized shooting solution for the printed right boundary
at ρ(b) and the AFTS right boundary at b. -/

open Set Filter Topology
namespace TimeScale.SelfAdjoint.Characteristic4100
noncomputable section

def printedRb {T : TimeScale} (P : SLProblem T) (x : ℝ → ℝ) : ℝ :=
  P.γ * x (T.ρ P.b) + P.δ * T.deltaDeriv x (T.ρ P.b)

def printedChar {T : TimeScale} (P : SLProblem T) (lam : ℝ) := printedRb P (P.sol lam)

/-- Definition 4.92 with both terms of the printed right boundary evaluated at ρ(b). -/
def PrintedEigenvalue {T : TimeScale} (P : SLProblem T) (lam : ℝ) : Prop :=
  ∃ x, IsSolution T 1 (fun t ↦ P.q t + lam) 0 x ∧
    P.Ra x = 0 ∧ printedRb P x = 0 ∧ ∃ t ∈ T, x t ≠ 0

def Exceptional {T : TimeScale} (P : SLProblem T) : Prop :=
  P.β = P.α * T.μ (T.ρ P.a) ∧ P.δ = 0 ∧ T.σ P.a = P.b

/-- The sharp criterion concerns the AFTS boundary convention. -/
theorem afts_limit_iff {T : TimeScale} (P : SLProblem T) :
    Tendsto P.charFun atBot atTop ↔ ¬ Exceptional P := by
  refine ⟨fun h he ↦ ?_, P.charFun_atBot⟩
  have eqn : P.charFun = fun _ ↦ T.μ P.a := funext fun l ↦ (P.charFun_eq_mu he l).1
  rw [eqn] at h
  exact not_tendsto_const_atTop _ _ h

abbrev Z := TimeScale.integers
private theorem rho_one : Z.ρ 1 = 0 := by simpa using rho_integers (1 : ℤ)
private theorem rho_two : Z.ρ 2 = 1 := by convert rho_integers (2 : ℤ) using 1; norm_num
private theorem sigma_zero : Z.σ 0 = 1 := by simpa using sigma_integers (0 : ℤ)
private theorem sigma_one : Z.σ 1 = 2 := by convert sigma_integers (1 : ℤ) using 1 <;> norm_num
private theorem mu_zero : Z.μ 0 = 1 := by simpa using mu_integers (0 : ℤ)
private theorem zero_mem : (0 : ℝ) ∈ Z := by simpa using intCast_mem_integers (0 : ℤ)

def exampleProblem : SLProblem Z where
  q := 0
  α := -1
  β := -1
  γ := 1
  δ := 0
  a := 1
  b := 2
  rdContinuous_q := Z.isRdContinuous_const 0
  a_mem := by simpa using intCast_mem_integers (1 : ℤ)
  b_mem := by rw [kappa_integers]; exact_mod_cast intCast_mem_integers (2 : ℤ)
  a_lt_b := by norm_num
  nondeg := by norm_num
  norm_a := by norm_num [rho_one, mu_zero]
  norm_b := by norm_num
  scattered_a := fun _ ↦ by simpa using isLeftScattered_integers (1 : ℤ)
  scattered_b := fun _ ↦ by simpa using isRightScattered_integers (2 : ℤ)



theorem exceptional_data : Exceptional exampleProblem := by
  change (-1 : ℝ) = -1 * Z.μ (Z.ρ 1) ∧ (0 : ℝ) = 0 ∧ Z.σ 1 = 2
  simp [rho_one, mu_zero, sigma_one]

theorem boundary_collapse (x : ℝ → ℝ) :
    exampleProblem.Ra x = -x 1 ∧ printedRb exampleProblem x = x 1 := by
  have hk : (0 : ℝ) ∈ Z.kappa := by rw [kappa_integers]; exact zero_mem
  have hd := (hasDeltaDerivAt_integers x (0 : ℤ)).deltaDeriv_eq (by simpa using hk)
  norm_num only [Int.cast_zero, zero_add] at hd
  change -1 * x (Z.ρ 1) + -1 * Z.deltaDeriv x (Z.ρ 1) = _ ∧
    1 * x (Z.ρ 2) + 0 * Z.deltaDeriv x (Z.ρ 2) = _
  rw [rho_one, rho_two, hd]
  constructor <;> ring

private theorem at_one (l : ℝ) : exampleProblem.sol l 1 = 0 := by
  have h := exampleProblem.sol_a l
  change exampleProblem.sol l 1 = -1 - -1 * Z.μ (Z.ρ 1) at h
  simpa [rho_one, mu_zero] using h

theorem characteristic_values (l : ℝ) : printedChar exampleProblem l = 0 ∧ exampleProblem.charFun l = 1 := by
  refine ⟨(boundary_collapse _).2.trans (at_one l), ?_⟩
  have h := (exampleProblem.charFun_eq_mu exceptional_data l).1
  have hm : Z.μ 1 = 1 := by simpa using mu_integers (1 : ℤ)
  exact h.trans hm

private theorem at_two (l : ℝ) : exampleProblem.sol l 2 = 1 := by
  have h := (characteristic_values l).2
  change 1 * exampleProblem.sol l 2 + 0 * Z.deltaDeriv (exampleProblem.sol l) 2 = 1 at h
  simpa using h

theorem spectra (l : ℝ) : PrintedEigenvalue exampleProblem l ∧ ¬ exampleProblem.IsEigenvalue l := by
  refine ⟨⟨exampleProblem.sol l, (exampleProblem.sol_spec l).1, ?_, (characteristic_values l).1, ?_⟩, ?_⟩
  · rw [(boundary_collapse _).1, at_one, neg_zero]
  · refine ⟨_, Z.rho_mem exampleProblem.a_mem, ?_⟩
    rw [exampleProblem.sol_rho_a]; norm_num [exampleProblem]
  · intro h
    have hz := (exampleProblem.isEigenvalue_iff l).mp h
    linarith [(characteristic_values l).2]

def shifted (l t : ℝ) := exampleProblem.sol l (Z.σ t)

theorem shifted_inner (ν l : ℝ) : exampleProblem.inner (shifted ν) (shifted l) = 1 := by
  let f := fun t ↦ shifted ν t * shifted l t
  change Z.deltaIntegral f (Z.ρ 1) 2 = 1
  rw [rho_one]
  have h := integers_deltaIntegral_eq_sum f (m := 0) (n := 2) (by decide)
  have hi : Finset.Ico (0 : ℤ) 2 = {0,1} := by decide
  rw [hi] at h
  simpa [f, shifted, sigma_zero, sigma_one, show (1 : ℝ) + 1 = 2 by norm_num, at_one, at_two] using h

/-- (4.55), including its right side in the book's norm notation. -/
theorem hypothesis455 (l : ℝ) :
    Tendsto (fun ν ↦ exampleProblem.inner (shifted ν) (shifted l)) (𝓝 l)
      (𝓝 ((exampleProblem.norm (shifted l)) ^ 2)) := by
  simp only [SLProblem.norm, shifted_inner, Real.sqrt_one, one_pow]
  exact tendsto_const_nhds

/-- Neither convention affects the textbook zero count of the shooting solution. -/
theorem zero_count (l : ℝ) : exampleProblem.zeroCount l = 0 := by
  have hg : exampleProblem.genZeros (exampleProblem.sol l) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨⟨k, rfl⟩, h⟩
    change (1 < (k : ℝ) ∧ (k : ℝ) < 2 ∧ _) ∨
      (1 < (k : ℝ) ∧ (k : ℝ) ≤ 2 ∧ _ ∧ _) at h
    rcases h with ⟨ha, hb, _⟩ | ⟨ha, hb, _, hneg⟩
    · have h1 : (1 : ℤ) < k := by exact_mod_cast ha
      have h2 : k < (2 : ℤ) := by exact_mod_cast hb
      omega
    · have h1 : (1 : ℤ) < k := by exact_mod_cast ha
      have h2 : k ≤ (2 : ℤ) := by exact_mod_cast hb
      obtain rfl : k = 2 := by omega
      norm_num [rho_two, at_one, at_two] at hneg
  simp [SLProblem.zeroCount, hg]

theorem failed_limits :
    ¬ Tendsto (printedChar exampleProblem) atBot atTop ∧ ¬ Tendsto exampleProblem.charFun atBot atTop := by
  have h : printedChar exampleProblem = fun _ ↦ 0 := funext fun l ↦ (characteristic_values l).1
  exact ⟨h ▸ not_tendsto_const_atTop _ _, fun hlim ↦ (afts_limit_iff exampleProblem).mp hlim exceptional_data⟩

#print axioms afts_limit_iff
#print axioms boundary_collapse
#print axioms characteristic_values
#print axioms spectra
#print axioms shifted_inner
#print axioms hypothesis455
#print axioms zero_count
#print axioms failed_limits
end
end TimeScale.SelfAdjoint.Characteristic4100
