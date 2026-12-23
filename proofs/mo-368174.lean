import OMAStatements.S_mo_368174
import Mathlib.Tactic.FinCases

-- Credit: @PianothShaveck
-- Source: https://mathoverflow.net/questions/368174
-- Permutations from Buser-Conway-Doyle-Semmler, section 4.
-- Crux: separate every pair of tiles by an integer normal. Equality
-- forces the entire support onto labels identified by the side walk.
namespace OMA.S_mo_368174
noncomputable section

def V : Atlas := ![![![(0, 0), (20, 0), (5, 15)], ![(20, 20), (20, 0), (5, 15)], ![(0, 0), (-16, 12), (5, 15)], ![(0, 0), (-16, -12), (5, -15)], ![(0, 0), (20, 0), (5, -15)], ![(-4, 28), (-16, 12), (5, 15)], ![(20, 20), (20, 0), (35, 15)]], ![![(0, 0), (20, 0), (5, 15)], ![(0, 0), (-16, 12), (5, 15)], ![(0, 0), (20, 0), (5, -15)], ![(20, -20), (20, 0), (5, -15)], ![(20, 20), (20, 0), (5, 15)], ![(0, 0), (-16, 12), (-13, -9)], ![(20, 20), (8, 36), (5, 15)]]]
def N : Fin 2 → I → I → Z := ![![![(0, 0), (1, 1), (-3, 1), (-1, -1), (0, -1), (-4, 3), (4, 2)], ![(0, 0), (0, 0), (-1, 0), (-1, -1), (-2, -4), (-1, 0), (1, 0)], ![(0, 0), (0, 0), (0, 0), (1, -7), (1, -7), (-1, 7), (3, -1)], ![(0, 0), (0, 0), (0, 0), (0, 0), (3, 1), (-3, 4), (3, 1)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (3, 1)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, -3)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]], ![![(0, 0), (-3, 1), (0, -1), (1, -2), (1, 1), (-1, -1), (0, 1)], ![(0, 0), (0, 0), (1, -7), (3, -1), (1, 0), (-3, -4), (3, 4)], ![(0, 0), (0, 0), (0, 0), (1, -1), (1, 2), (-1, 1), (0, 1)], ![(0, 0), (0, 0), (0, 0), (0, 0), (1, 3), (-1, 0), (1, 3)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 3)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 4)], ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]]
def W : Fin 2 → I → I → List C := ![![![[],[0],[1],[2,1],[2],[1,0],[0,2]],![[0],[],[0,1],[0,2,1],[0,2],[0,1,0],[2]],![[1],[1,0],[],[1,2,1],[1,2],[0],[1,0,2]],![[1,2],[1,2,0],[1,2,1],[],[1],[1,2,1,0],[1,2,0,2]],![[2],[2,0],[2,1],[1],[],[2,1,0],[2,0,2]],![[0,1],[0,1,0],[0],[0,1,2,1],[0,1,2],[],[0,1,0,2]],![[2,0],[2],[2,0,1],[2,0,2,1],[2,0,2],[2,0,1,0],[]]],![![[],[1],[2],[2,0],[0],[1,2],[0,1]],![[1],[],[1,2],[1,2,0],[1,0],[2],[1,0,1]],![[2],[2,1],[],[0],[2,0],[2,1,2],[2,0,1]],![[0,2],[0,2,1],[0],[],[0,2,0],[0,2,1,2],[0,2,0,1]],![[0],[0,1],[0,2],[0,2,0],[],[0,1,2],[1]],![[2,1],[2],[2,1,2],[2,1,2,0],[2,1,0],[],[2,1,0,1]],![[1,0],[1,0,1],[1,0,2],[1,0,2,0],[1],[1,0,1,2],[]]]]
def M : I → I → ℤ := ![![1, 0, 0, 1, 0, 1, 1], ![0, 0, 1, 0, 1, 1, 1], ![0, 1, 0, 1, 1, 1, 0], ![1, 0, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 0, 0, 1], ![1, 1, 1, 0, 0, 1, 0], ![1, 1, 0, 0, 1, 0, 1]]

def dot (n x : Z) := n.1*x.1 + n.2*x.2
def det (a : C → Z) :=
  ((a 0).1-(a 2).1)*((a 1).2-(a 2).2) - ((a 1).1-(a 2).1)*((a 0).2-(a 2).2)

lemma lengths : ∀ b i k l, d2 (V b i k) (V b i l) = d2 (base k) (base l) := by
  decide +kernel
lemma sides : ∀ b i c k, k ≠ c → V b i k = V b (side b c i) k := by
  decide +kernel
lemma regular : ∀ b i, det (V b i) ≠ 0 := by decide +kernel
lemma bounds : ∀ i j k l, d2 (V 1 i k) (V 1 j l) ≤ 3280 := by decide +kernel
lemma matrices : transplant M := by
  unfold transplant
  simp only [Fin.sum_univ_succ]
  decide +kernel
lemma walk : ∀ b i j, (W b i j).foldl (fun x c => side b c x) i = j ∧
    ∀ k ∈ W b i j, V b i k ≠ V b j k := by decide +kernel
lemma cuts : ∀ b i j, i < j → ∀ k l,
    dot (N b i j) (V b i k) ≤ dot (N b i j) (V b j l) ∧
    (dot (N b i j) (V b i k) = dot (N b i j) (V b j l) → V b i k = V b j k) := by
  decide +kernel

def z (p : Z) : ℂ := ⟨p.1,p.2⟩
def proj (n : Z) : ℂ →ₗ[ℝ] ℝ := n.1 • Complex.reLm + n.2 • Complex.imLm

lemma ps (n : Z) (a : C → Z) (u : C → ℝ) :
    proj n (pt a u) = ∑ k, u k * (dot n (a k) : ℝ) := by
  unfold pt
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  simp [proj, dot, zsmul_eq_mul]

lemma inj (a : C → Z) (hd : det a ≠ 0) (u v : C → ℝ) (hu : simplex u) (hv : simplex v)
    (e : pt a u = pt a v) : u = v := by
  have hx := ps (1,0) a u
  rw [e, ps] at hx
  have hy := ps (0,1) a u
  rw [e, ps] at hy
  have hs := hu.2.trans hv.2.symm
  simp [dot,Fin.sum_univ_succ] at hx hy hs
  have nz : (det a : ℝ) ≠ 0 := by exact_mod_cast hd
  have h0 : u 0 = v 0 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (det a : ℝ) * (u 0 - v 0) = 0 from ?_)).resolve_left nz
    unfold det
    push_cast
    linear_combination ((a 2).2 - ((a 1).2:ℝ))*hx +
      ((a 1).1 - ((a 2).1:ℝ))*hy + ((a 2).2 * ((a 1).1:ℝ) - (a 1).2 * ((a 2).1:ℝ))*hs
  have h1 : u 1 = v 1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (det a : ℝ) * (u 1 - v 1) = 0 from ?_)).resolve_left nz
    unfold det
    push_cast
    linear_combination ((a 0).2 - ((a 2).2:ℝ))*hx +
      ((a 2).1 - ((a 0).1:ℝ))*hy + ((a 0).2 * ((a 2).1:ℝ) - (a 2).2 * ((a 0).1:ℝ))*hs
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · change u 2 = v 2
    linarith


lemma ordered (b : Fin 2) (i j : I) (h : i < j) (u v : C → ℝ)
    (hu : simplex u) (hv : simplex v) (e : pt (V b i) u = pt (V b j) v) :
    u = v ∧ ∀ k, V b i k ≠ V b j k → u k = 0 := by
  let n := N b i j
  let a (k : C) := (dot n (V b i k) : ℝ)
  let d (l : C) := (dot n (V b j l) : ℝ)
  let t := ∑ l, v l * d l
  have le (k l : C) : a k ≤ d l := by
    exact Int.cast_le.mpr (cuts b i j h k l).1
  have pos (k : C) : 0 ≤ u k * (t - a k) := by
    apply mul_nonneg (hu.1 k)
    apply sub_nonneg.mpr
    calc
      a k = ∑ l, v l * a k := by rw [← Finset.sum_mul,hv.2,one_mul]
      _ ≤ t := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (le k l) (hv.1 l)
  have he : (∑ k, u k * a k) = t := (ps n _ u).symm.trans ((congrArg (proj n) e).trans (ps n _ v))
  have hz : (∑ k, u k * (t - a k)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hu.2,one_mul,he,sub_self]
  have zero (k : C) (ne : V b i k ≠ V b j k) : u k = 0 := by
    have lt (l : C) : a k < d l := lt_of_le_of_ne (le k l) (by
      intro hx
      exact ne ((cuts b i j h k l).2 (Int.cast_injective (α := ℝ) hx)))
    obtain ⟨l,hl⟩ : ∃ l, 0 < v l := by
      by_contra! hh
      have z : v = 0 := funext fun l => le_antisymm (hh l) (hv.1 l)
      have := hv.2
      simp [z] at this
    have hk : a k < t := by
      calc
        a k = ∑ l, v l * a k := by rw [← Finset.sum_mul,hv.2,one_mul]
        _ < t := Finset.sum_lt_sum (fun m _ => mul_le_mul_of_nonneg_left (le k m) (hv.1 m))
          ⟨l,Finset.mem_univ _,mul_lt_mul_of_pos_left (lt l) hl⟩
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun m _ => pos m)).mp hz k (Finset.mem_univ _))).resolve_right (sub_ne_zero.mpr hk.ne')
  refine ⟨inj _ (regular b j) u v hu hv (Eq.trans ?_ e),zero⟩
  apply Finset.sum_congr rfl
  intro k _
  by_cases ne : V b i k = V b j k
  · rw [ne]
  · rw [zero k ne,zero_smul,zero_smul]

lemma crossSide (b : Fin 2) (i : I) (w : List C) (u : C → ℝ)
    (h : ∀ c ∈ w, u c = 0) :
    pt (V b i) u = pt (V b (w.foldl (fun x c => side b c x) i)) u := by
  induction w generalizing i with
  | nil => rfl
  | cons c w ih =>
    refine Eq.trans ?_ (ih (side b c i) fun d hd => h d (List.mem_cons_of_mem _ hd))
    apply Finset.sum_congr rfl
    intro k _
    by_cases he : k = c
    · rw [h k (by simp [he]),zero_smul,zero_smul]
    · rw [sides b i c k he]

lemma exactGlue (b : Fin 2) (i j : I) (u v : C → ℝ) (hu : simplex u) (hv : simplex v) :
    pt (V b i) u = pt (V b j) v ↔ u = v ∧ linked b u i j := by
  constructor
  · intro e
    have hh : u = v ∧ ∀ k, V b i k ≠ V b j k → u k = 0 := by
      rcases lt_trichotomy i j with h|h|h
      · exact ordered b i j h u v hu hv e
      · subst j
        exact ⟨inj _ (regular b i) u v hu hv e,fun _ ne => (ne rfl).elim⟩
      · obtain ⟨rfl,zr⟩ := ordered b j i h v u hv hu e.symm
        exact ⟨rfl,fun k ne => zr k (Ne.symm ne)⟩
    exact ⟨hh.1,W b i j,fun c hc => hh.2 c ((walk b i j).2 c hc),(walk b i j).1⟩
  · rintro ⟨rfl,w,h,rfl⟩
    exact crossSide b i w u h

lemma sqDist (p q : Z) : dist (z p) (z q) ^ 2 = (d2 p q : ℝ) := by
  rw [dist_eq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply,z,d2,pow_two]

lemma ball (a : C → Z) (u : C → ℝ) (hu : simplex u) (q : ℂ)
    (h : ∀ k, dist (z (a k)) q ≤ Real.sqrt 3280) : dist (pt a u) q ≤ Real.sqrt 3280 := by
  rw [dist_eq_norm]
  have e : pt a u - q = ∑ k, u k • (z (a k) - q) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_smul,hu.2,one_smul]
    rfl
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k, u k * Real.sqrt 3280 := Finset.sum_le_sum fun k _ => by
      rw [norm_smul,Real.norm_of_nonneg (hu.1 k)]
      exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using h k) (hu.1 k)
    _ = _ := by rw [← Finset.sum_mul,hu.2,one_mul]

end
end OMA.S_mo_368174
open OMA.S_mo_368174

theorem OMA.solution : type_of% @OMA.S_mo_368174.main := by
  refine ⟨V,fun b => by fin_cases b <;> rfl,lengths,sides,exactGlue,?_,?_,M,matrices⟩
  · refine ⟨3,6,![0,1,0],![0,0,1],?_,?_,?_⟩
    · constructor
      · intro k; fin_cases k <;> norm_num
      · norm_num [Fin.sum_univ_succ]
    · constructor
      · intro k; fin_cases k <;> norm_num
      · norm_num [Fin.sum_univ_succ]
    · simp only [pt, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Finset.univ_eq_empty, Finset.sum_empty, zero_smul, one_smul, add_zero, zero_add]
      change 3330 ≤ dist (z (-16,-12)) (z (35,15)) ^ 2
      rw [sqDist]
      norm_num [d2]
  · intro i j u v hu hv
    apply (Real.le_sqrt (dist_nonneg) (by norm_num)).mp
    apply ball _ _ hu
    intro k
    rw [dist_comm]
    apply ball _ _ hv
    intro l
    apply (Real.le_sqrt (dist_nonneg) (by norm_num)).mpr
    rw [sqDist]
    exact_mod_cast bounds j i l k
