import FormalConjectures.ErdosProblems.«1085»
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

open scoped EuclideanGeometry Finset Sym2

theorem OMA.solution : type_of% @Erdos1085.erdos_1085.variants.lower_d4_lenz := by
  classical
  intro d hd
  let p := d / 2
  have hp : 0 < p := by omega
  refine ⟨(p : ℝ) ^ 2 + 1, fun n => ?_⟩
  let a (i : Fin n) : Fin d := ⟨2 * ((i : ℕ) % p), by have := Nat.mod_lt (i : ℕ) hp; omega⟩
  let b (i : Fin n) : Fin d := ⟨2 * ((i : ℕ) % p) + 1, by have := Nat.mod_lt (i : ℕ) hp; omega⟩
  have hab (i j : Fin n) : a i ≠ b j := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  let x (i : Fin n) : ℝ := 1 / ((i.val : ℝ) + 4)
  let y (i : Fin n) : ℝ := Real.sqrt (1 / 2 - x i ^ 2)
  have hx (i : Fin n) : 0 < x i := by dsimp [x]; positivity
  have hxy (i : Fin n) : x i ^ 2 + y i ^ 2 = 1 / 2 := by
    have : x i ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
    rw [show y i ^ 2 = 1 / 2 - x i ^ 2 from Real.sq_sqrt (by nlinarith [hx i])]; ring
  let v (i : Fin n) : ℝ^d := WithLp.toLp 2 fun c => if c = a i then x i else if c = b i then y i else 0
  have hnorm (i : Fin n) : ∑ c, (v i c) ^ 2 = 1 / 2 := by
    simpa [v, ite_pow, Finset.sum_ite, Finset.filter_eq', (hab i i).symm] using hxy i
  have hinj : Function.Injective v := fun i j hij => by
    have hc := congrArg (fun z : ℝ^d => z (a i)) hij; dsimp [v] at hc; rw [if_pos rfl] at hc
    by_cases h : a i = a j
    · rw [if_pos h] at hc; exact Fin.ext (by simpa [x] using hc)
    · rw [if_neg h, if_neg (hab i j)] at hc; exact ((hx i).ne' hc).elim
  have hdist (i j : Fin n) (h : (i : ℕ) % p ≠ (j : ℕ) % p) : dist (v i) (v j) = 1 := by
    have ht (c : Fin d) : (v i c - v j c) ^ 2 = (v i c) ^ 2 + (v j c) ^ 2 := by
      have ha : a i ≠ a j := fun e => h (by have := congrArg Fin.val e; dsimp [a] at this; omega)
      have hb : b i ≠ b j := fun e => h (by have := congrArg Fin.val e; dsimp [b] at this; omega)
      by_cases h1 : c = a i
      · subst c; simp [v, ha, hab]
      · by_cases h2 : c = b i
        · subst c; simp [v, (hab j i).symm, hb]
        · simp [v, h1, h2]
    have hsq : dist (v i) (v j) ^ 2 = 1 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]; simp_rw [PiLp.sub_apply, ht]
      rw [Finset.sum_add_distrib, hnorm i, hnorm j]; norm_num
    nlinarith [dist_nonneg (x := v i) (y := v j)]
  let ve : Fin n ↪ (ℝ^d) := ⟨v, hinj⟩
  let S : Finset (ℝ^d) := Finset.univ.map ve
  have hedge : (SimpleGraph.turanGraph n p).edgeFinset.card ≤ unitDistNum S := by
    refine Finset.card_le_card_of_injOn (Sym2.map ve) (fun e he => ?_) (Sym2.map.injective hinj).injOn
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.turanGraph_adj] at he
      change s(ve i, ve j) ∈ _
      refine Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨by simp [S], by simp [S]⟩, ?_⟩
      have hout : s((Quot.out s(ve i, ve j)).1, (Quot.out s(ve i, ve j)).2) = s(ve i, ve j) := Quot.out_eq _
      rcases Sym2.eq_iff.mp hout with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂]; exact hdist i j he
      · rw [h₁, h₂, dist_comm]; exact hdist i j he
  have hle : (SimpleGraph.turanGraph n p).edgeFinset.card ≤ Erdos1085.f d n := hedge.trans <| by
    refine le_ciSup₂ (f := fun (T : Finset (ℝ^d)) (_ : T.card = n) => unitDistNum T) ⟨n.choose 2, fun k hk => ?_⟩ S (by simp [S])
    rcases Set.mem_iUnion.mp hk with ⟨T, hT⟩; obtain ⟨hc, rfl⟩ := Set.mem_range.mp hT
    simpa only [hc] using unitDistNum_le_choose_two T
  refine le_trans ?_ (by exact_mod_cast hle : ((SimpleGraph.turanGraph n p).edgeFinset.card : ℝ) ≤ Erdos1085.f d n)
  let r := n % p; let A := (n ^ 2 - r ^ 2) * (p - 1); let B := 2 * p
  set c : ℝ := ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ))
  have hsub : r ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.mod_le _ _) _
  have hdiv : (A : ℝ) / B - 1 ≤ (A / B : ℕ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    exact_mod_cast (Nat.lt_div_mul_add (a := A) (by omega : 0 < B)).le.trans (by ring_nf; rfl)
  have hA : (A : ℝ) / B = c * (n : ℝ) ^ 2 - c * (r : ℝ) ^ 2 := by
    simp only [A, B, c, Nat.cast_mul, Nat.cast_sub hsub, Nat.cast_pow, Nat.cast_ofNat]; ring
  have hc1 : c ≤ 1 := (div_le_iff₀ (by positivity)).2 (by norm_cast; omega)
  have hr2 : (r : ℝ) ^ 2 ≤ p ^ 2 := by exact_mod_cast Nat.pow_le_pow_left (Nat.mod_lt _ hp).le 2
  have herr : c * (r : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by nlinarith [sq_nonneg (r : ℝ)]
  rw [SimpleGraph.card_edgeFinset_turanGraph]
  change c * (n : ℝ) ^ 2 - ((p : ℝ) ^ 2 + 1) ≤ ((A / B + r.choose 2 : ℕ) : ℝ)
  push_cast; linarith [Nat.cast_nonneg (α := ℝ) (r.choose 2)]
