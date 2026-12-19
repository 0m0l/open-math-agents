-- Credit: @zhibuzhibu
import OMAStatements.S_mo_508253

namespace OMA.Work

open Set
open scoped ContDiff
open OMA.S_mo_508253

noncomputable def basis : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ

def rho (x : ℝ) := x * (x - 1)
def domain : Set ℝ := {x | rho x < 0}
def a (_ _ : Unit) (x : ℝ) := x ^ 2
def b (_ : Unit) (x : ℝ) := 4 * x
def u (x : ℝ) := x - x ^ 4
def v (x : ℝ) := x ^ 2 - x ^ 3

lemma domain_eq : domain = Ioo 0 1 := by
  ext x
  change x * (x - 1) < 0 ↔ 0 < x ∧ x < 1
  constructor
  · intro hx
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x - 1)]
  · rintro ⟨hx, hx1⟩
    exact mul_neg_of_pos_of_neg hx (by linarith)

lemma closure_bounds {x : ℝ} (hx : x ∈ closure domain) : x ∈ Icc 0 1 := by
  rw [domain_eq] at hx
  exact closure_minimal Ioo_subset_Icc_self isClosed_Icc hx

lemma frontier_points {x : ℝ} (hx : x ∈ frontier domain) : x = 0 ∨ x = 1 := by
  have hc := closure_bounds (frontier_subset_closure hx)
  rw [domain_eq] at hx
  have hn : x ∉ Ioo (0 : ℝ) 1 := by
    simpa only [frontier, isOpen_Ioo.interior_eq, mem_sdiff] using hx.2
  by_cases h0 : x = 0
  · exact Or.inl h0
  · right
    by_contra h1
    apply hn
    exact ⟨lt_of_le_of_ne hc.1 (Ne.symm h0), lt_of_le_of_ne hc.2 h1⟩

lemma rho_smooth : ContDiff ℝ ∞ rho := by
  unfold rho
  fun_prop

lemma rho_deriv (x : ℝ) : HasDerivAt rho (2 * x - 1) x := by
  unfold rho
  have he : 2 * x - 1 = 1 * (x - 1) + x * 1 := by ring
  rw [he]
  exact (hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const 1)

lemma rho_regular (x : ℝ) (hx : rho x = 0) : fderiv ℝ rho x ≠ 0 := by
  intro hz
  have he := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hz
  rw [(rho_deriv x).hasFDerivAt.fderiv] at he
  have he' : 2 * x - 1 = 0 := by simpa using he
  unfold rho at hx
  nlinarith

lemma domain_connected : IsConnected domain := by
  rw [domain_eq]
  exact isConnected_Ioo (by norm_num)

lemma domain_bounded : Bornology.IsBounded domain := by
  rw [domain_eq]
  exact (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).isBounded.subset Ioo_subset_Icc_self

lemma a_holder (i j : Unit) : Holder 1 (closure domain) (a i j) := by
  refine ⟨2, by norm_num, ?_⟩
  intro x hx y hy
  have hx' := closure_bounds hx
  have hy' := closure_bounds hy
  simp only [a, Real.rpow_one, Real.dist_eq]
  calc
    |x ^ 2 - y ^ 2| = |x - y| * |x + y| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ |x - y| * 2 := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
    _ = 2 * |x - y| := by ring

lemma b_holder (i : Unit) : Holder 1 (closure domain) (b i) := by
  refine ⟨4, by norm_num, ?_⟩
  intro x hx y hy
  simp only [b, Real.rpow_one, Real.dist_eq]
  calc
    |4 * x - 4 * y| = |(4 : ℝ) * (x - y)| := by congr 1 <;> ring
    _ = 4 * |x - y| := by rw [abs_mul]; norm_num
    _ ≤ 4 * |x - y| := le_rfl

lemma elliptic (x : ℝ) (hx : x ∈ domain) (ξ : Unit → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ i, ∑ j, a i j x * ξ i * ξ j := by
  have hx' : 0 < x := ((congrArg (fun S : Set ℝ => x ∈ S) domain_eq).mp hx).1
  have hne : ξ () ≠ 0 := by
    intro hz
    apply hξ
    funext i
    cases i
    exact hz
  have hp := mul_pos (sq_pos_of_pos hx') (sq_pos_of_ne_zero hne)
  simpa [a, pow_two, mul_assoc] using hp

lemma pd_from_deriv (f g : ℝ → ℝ) (h : ∀ x, HasDerivAt f (g x) x) (i : Unit) :
    pd basis f i = g := by
  funext x
  simp [pd, basis, (h x).hasFDerivAt.fderiv]

lemma u_deriv (x : ℝ) : HasDerivAt u (1 - 4 * x ^ 3) x := by
  unfold u
  have he : 1 - 4 * x ^ 3 = 1 - (4 : ℝ) * x ^ (4 - 1) * 1 := by norm_num
  rw [he]
  exact (hasDerivAt_id x).sub ((hasDerivAt_id x).pow 4)

lemma du_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - 4 * y ^ 3) (-12 * x ^ 2) x := by
  have he : -12 * x ^ 2 = -(4 * ((3 : ℝ) * x ^ (3 - 1) * 1)) := by
    norm_num
    ring
  rw [he]
  exact (((hasDerivAt_id x).pow 3).const_mul 4).const_sub 1

lemma v_deriv (x : ℝ) : HasDerivAt v (2 * x - 3 * x ^ 2) x := by
  unfold v
  have he : 2 * x - 3 * x ^ 2 =
      (2 : ℝ) * x ^ (2 - 1) * 1 - (3 : ℝ) * x ^ (3 - 1) * 1 := by norm_num
  rw [he]
  exact ((hasDerivAt_id x).pow 2).sub ((hasDerivAt_id x).pow 3)

lemma dv_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * y - 3 * y ^ 2) (2 - 6 * x) x := by
  have he : 2 - 6 * x = 2 * 1 - 3 * ((2 : ℝ) * x ^ (2 - 1) * 1) := by
    norm_num
    ring
  rw [he]
  exact ((hasDerivAt_id x).const_mul 2).sub
    (((hasDerivAt_id x).pow 2).const_mul 3)

lemma op_u (x : ℝ) : op basis a b u x = 4 * u x := by
  have hd := pd_from_deriv u (fun y => 1 - 4 * y ^ 3) u_deriv
  have hdd := pd_from_deriv (fun y => 1 - 4 * y ^ 3) (fun y => -12 * y ^ 2) du_deriv
  simp [op, hd, hdd, a, b, u]
  <;> ring

lemma op_v (x : ℝ) : op basis a b v x = 6 * v x := by
  have hd := pd_from_deriv v (fun y => 2 * y - 3 * y ^ 2) v_deriv
  have hdd := pd_from_deriv (fun y => 2 * y - 3 * y ^ 2) (fun y => 2 - 6 * y) dv_deriv
  simp [op, hd, hdd, a, b, v]
  <;> ring

lemma positive_u : PositivePair domain (op basis a b) 4 u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    unfold u
    fun_prop
  · unfold u
    fun_prop
  · intro x hx
    rcases frontier_points hx with rfl | rfl <;> norm_num [u]
  · intro x hx
    have hx' : 0 < x ∧ x < 1 := by simpa only [domain_eq, mem_Ioo] using hx
    refine ⟨?_, op_u x⟩
    have h1 : 0 < 1 - x := by linarith
    have h2 : 0 < x ^ 2 + x + 1 := by nlinarith [sq_nonneg x]
    have hp := mul_pos (mul_pos hx'.1 h1) h2
    unfold u
    nlinarith

lemma positive_v : PositivePair domain (op basis a b) 6 v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    unfold v
    fun_prop
  · unfold v
    fun_prop
  · intro x hx
    rcases frontier_points hx with rfl | rfl <;> norm_num [v]
  · intro x hx
    have hx' : 0 < x ∧ x < 1 := by simpa only [domain_eq, mem_Ioo] using hx
    refine ⟨?_, op_v x⟩
    have hp := mul_pos (sq_pos_of_pos hx'.1) (show 0 < 1 - x by linarith)
    unfold v
    nlinarith

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508253.main) := by
  intro h
  open OMA.Work in
    obtain ⟨eig, w, hw, huniq⟩ := h ℝ Unit basis rho rho_smooth rho_regular
      domain_connected domain_bounded 1 a b (by norm_num) (by norm_num)
      a_holder b_holder (by intros; rfl) elliptic
    have h4 := (huniq 4 u positive_u).1
    have h6 := (huniq 6 v positive_v).1
    linarith
