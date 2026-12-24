import OMAStatements.S_mo_446769
import Mathlib
-- Credit: @pankajarm

namespace OMA.X149W3

def Lx (K : Type) [Field K] : (Fin 9 → K) →ₗ[K] (Fin 9 → K) where
  toFun w := ![0, w 0, w 1, w 2, w 3, w 4, 0, w 6, w 7]
  map_add' a b := by ext j; fin_cases j <;> simp
  map_smul' c a := by ext j; fin_cases j <;> simp

def Ly (K : Type) [Field K] : (Fin 9 → K) →ₗ[K] (Fin 9 → K) where
  toFun w := ![0, 0, 0, -w 6, w 7, -w 8, w 0, -w 1, w 2]
  map_add' a b := by ext j; fin_cases j <;> simp [add_comm]
  map_smul' c a := by ext j; fin_cases j <;> simp

def Mg {Q : Type} [Ring Q] (X Y : Q) : Fin 9 → Q :=
  ![1, X, X * X, X * (X * X), X * (X * (X * X)), X * (X * (X * (X * X))), Y, X * Y, X * (X * Y)]

lemma x3y_of {Q : Type} [Ring Q] (X Y : Q) (h2 : ∀ z : Q, z + z = 0 → z = 0)
    (hyx : Y * X = -(X * Y)) (hyy : Y * Y = -(X * (X * X))) : X * (X * (X * Y)) = 0 := by
  have hyxa : ∀ a, Y * (X * a) = -(X * (Y * a)) := by
    intro a; rw [← mul_assoc, hyx]; simp [mul_assoc]
  have e1 : Y * (Y * Y) = X * (X * (X * Y)) := by
    rw [hyy]; simp only [mul_neg, hyxa, hyx, neg_neg]
  have e2 : (Y * Y) * Y = -(X * (X * (X * Y))) := by
    rw [hyy]; simp [mul_assoc]
  apply h2
  rw [mul_assoc] at e2
  rw [← e1] at e2 ⊢
  nth_rewrite 2 [e2]
  simp

lemma tables {K Q : Type} [Field K] [Ring Q] [Algebra K Q] (X Y : Q)
    (h2 : ∀ z : Q, z + z = 0 → z = 0)
    (hyx : Y * X = -(X * Y)) (hyy : Y * Y = -(X * (X * X))) (w : Fin 9 → K) :
    X * (∑ i, w i • Mg X Y i) = ∑ i, (Lx K w) i • Mg X Y i ∧
    Y * (∑ i, w i • Mg X Y i) = ∑ i, (Ly K w) i • Mg X Y i := by
  have x3y := x3y_of X Y h2 hyx hyy
  have hyxa : ∀ a, Y * (X * a) = -(X * (Y * a)) := by
    intro a; rw [← mul_assoc, hyx]; simp [mul_assoc]
  have hyya : ∀ a, Y * (Y * a) = -(X * (X * (X * a))) := by
    intro a; rw [← mul_assoc, hyy]; simp [mul_assoc]
  have x6 : X * (X * (X * (X * (X * X)))) = 0 := by
    have : X * (X * X) = -(Y * Y) := by rw [hyy, neg_neg]
    rw [this]
    have e : X * (X * (X * (Y * Y))) = (X * (X * (X * Y))) * Y := by simp [mul_assoc]
    simp only [mul_neg, e, x3y, zero_mul, neg_zero]
  constructor
  · simp [Fin.sum_univ_succ, Mg, Lx, mul_add, x6, x3y]
  · simp [Fin.sum_univ_succ, Mg, Ly, mul_add, x3y, hyxa, hyx, hyy]
    abel

open OMA.S_mo_446769

lemma word_cons (K : Type) [Field K] (a : Fin 2) (l : List (Fin 2)) :
    word K (a :: l) = FreeAlgebra.ι K a * word K l := by
  simp [word]

lemma word_append (K : Type) [Field K] (l l' : List (Fin 2)) :
    word K (l ++ l') = word K l * word K l' := by
  simp [word, List.prod_append]

lemma Jpow_anti (K : Type) [Field K] {m n : ℕ} (h : m ≤ n) : Jpow K n ≤ Jpow K m := by
  apply Submodule.span_mono
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, by omega, rfl⟩

lemma mul_word_mem (K : Type) [Field K] {m : ℕ} (l : List (Fin 2)) {a : FreeAlgebra K (Fin 2)}
    (ha : a ∈ Jpow K m) : a * word K l ∈ Jpow K (m + l.length) := by
  induction ha using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l', hl', rfl⟩ := hz
    exact Submodule.subset_span ⟨l' ++ l, by simp; omega, (word_append K l' l).symm⟩
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact Submodule.add_mem _ hu hv
  | smul r u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

lemma word_mul_mem (K : Type) [Field K] {m : ℕ} (l : List (Fin 2)) {a : FreeAlgebra K (Fin 2)}
    (ha : a ∈ Jpow K m) : word K l * a ∈ Jpow K (l.length + m) := by
  induction ha using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l', hl', rfl⟩ := hz
    exact Submodule.subset_span ⟨l ++ l', by simp; omega, (word_append K l l').symm⟩
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
  | smul r u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu

lemma Jpow_mul_left (K : Type) [Field K] (m : ℕ) (b : FreeAlgebra K (Fin 2)) :
    ∀ a ∈ Jpow K m, b * a ∈ Jpow K m := by
  induction b using FreeAlgebra.induction with
  | grade0 r =>
    intro a ha; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r ha
  | grade1 i =>
    intro a ha
    have := word_mul_mem K [i] ha
    have e : word K [i] = FreeAlgebra.ι K i := by simp [word]
    rw [e] at this
    exact Jpow_anti K (by simp) this
  | mul u v hu hv => intro a ha; rw [mul_assoc]; exact hu _ (hv _ ha)
  | add u v hu hv => intro a ha; rw [add_mul]; exact Submodule.add_mem _ (hu _ ha) (hv _ ha)

lemma Jpow_mul_right (K : Type) [Field K] (m : ℕ) (b : FreeAlgebra K (Fin 2)) :
    ∀ a ∈ Jpow K m, a * b ∈ Jpow K m := by
  induction b using FreeAlgebra.induction with
  | grade0 r =>
    intro a ha; rw [← Algebra.commutes, ← Algebra.smul_def]; exact Submodule.smul_mem _ r ha
  | grade1 i =>
    intro a ha
    have := mul_word_mem K [i] ha
    have e : word K [i] = FreeAlgebra.ι K i := by simp [word]
    rw [e] at this
    exact Jpow_anti K (by simp) this
  | mul u v hu hv => intro a ha; rw [← mul_assoc]; exact hv _ (hu _ ha)
  | add u v hu hv => intro a ha; rw [mul_add]; exact Submodule.add_mem _ (hu _ ha) (hv _ ha)

def J2 (K : Type) [Field K] : TwoSidedIdeal (FreeAlgebra K (Fin 2)) :=
  TwoSidedIdeal.mk' (Jpow K 2) (Submodule.zero_mem _) (fun hx hy => Submodule.add_mem _ hx hy)
    (fun hx => Submodule.neg_mem _ hx) (fun hy => Jpow_mul_left K 2 _ _ hy)
    (fun hx => Jpow_mul_right K 2 _ _ hx)

lemma mem_J2 (K : Type) [Field K] (a : FreeAlgebra K (Fin 2)) : a ∈ J2 K ↔ a ∈ Jpow K 2 := by
  simp [J2, TwoSidedIdeal.mem_mk']

def deg : Fin 9 → ℕ := ![0, 1, 2, 3, 4, 5, 1, 2, 3]

def VV (K : Type) [Field K] (k : ℕ) (w : Fin 9 → K) : Prop := ∀ i, deg i < k → w i = 0

lemma Lx_V (K : Type) [Field K] (k : ℕ) (w : Fin 9 → K) (hw : VV K k w) : VV K (k + 1) (Lx K w) := by
  intro i hi
  fin_cases i <;> simp [Lx] <;> apply hw <;> simp [deg] at hi ⊢ <;> omega

lemma Ly_V (K : Type) [Field K] (k : ℕ) (w : Fin 9 → K) (hw : VV K k w) : VV K (k + 1) (Ly K w) := by
  intro i hi
  fin_cases i <;> simp [Ly] <;> apply hw <;> simp [deg] at hi ⊢ <;> omega

def rho (K : Type) [Field K] : FreeAlgebra K (Fin 2) →ₐ[K] Module.End K (Fin 9 → K) :=
  FreeAlgebra.lift K ![Lx K, Ly K]

lemma rho_x (K : Type) [Field K] : rho K (FreeAlgebra.ι K 0) = Lx K := by simp [rho]
lemma rho_y (K : Type) [Field K] : rho K (FreeAlgebra.ι K 1) = Ly K := by simp [rho]

lemma Lgens (K : Type) [Field K] :
    Lx K * Ly K + Ly K * Lx K = 0 ∧ Ly K * Ly K + Lx K * Lx K * Lx K = 0 := by
  constructor <;> (apply LinearMap.ext; intro w; funext j; fin_cases j <;> simp [Lx, Ly])

lemma I_le_ker (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    TwoSidedIdeal.span {FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - (-1 : K) • (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0),
      FreeAlgebra.ι K 1 * FreeAlgebra.ι K 1 + FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0}
      ≤ TwoSidedIdeal.ker (rho K) := by
  rw [TwoSidedIdeal.span_le]
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
  obtain ⟨g1, g2⟩ := Lgens K
  rcases hz with rfl | rfl
  · simp [rho_x, rho_y, g1]
  · simp [rho_x, rho_y, g2]

lemma coord (K : Type) [Field K] (w : Fin 9 → K) :
    (∑ i, w i • Mg (Lx K) (Ly K) i) ![1, 0, 0, 0, 0, 0, 0, 0, 0] = w := by
  funext j
  fin_cases j <;> simp [Fin.sum_univ_succ, Mg, Lx, Ly]

lemma coordR (K : Type) [Field K] (w : Fin 9 → K) (hx : (∑ i, w i • Mg (Lx K) (Ly K) i) ![0, 1, 0, 0, 0, 0, 0, 0, 0] = 0)
    (hy : (∑ i, w i • Mg (Lx K) (Ly K) i) ![0, 0, 0, 0, 0, 0, 1, 0, 0] = 0) :
    ∀ j, j ≠ 5 → w j = 0 := by
  have ex := fun j => congrFun hx j
  have ey := fun j => congrFun hy j
  intro j hj
  fin_cases j
  · simpa [Fin.sum_univ_succ, Mg, Lx, Ly] using ex 1
  · simpa [Fin.sum_univ_succ, Mg, Lx, Ly] using ex 2
  · simpa [Fin.sum_univ_succ, Mg, Lx, Ly] using ex 3
  · simpa [Fin.sum_univ_succ, Mg, Lx, Ly] using ex 4
  · simpa [Fin.sum_univ_succ, Mg, Lx, Ly] using ex 5
  · exact absurd rfl hj
  · simpa [Fin.sum_univ_succ, Mg, Lx, Ly] using ex 7
  · simpa [Fin.sum_univ_succ, Mg, Lx, Ly] using ey 4
  · simpa [Fin.sum_univ_succ, Mg, Lx, Ly] using ey 5

lemma coordL (K : Type) [Field K] (w : Fin 9 → K) (hx : Lx K w = 0) (hy : Ly K w = 0) :
    ∀ j, j ≠ 5 → w j = 0 := by
  have ex := fun j => congrFun hx j
  have ey := fun j => congrFun hy j
  intro j hj
  fin_cases j
  · simpa [Lx] using ex 1
  · simpa [Lx] using ex 2
  · simpa [Lx] using ex 3
  · simpa [Lx] using ex 4
  · simpa [Lx] using ex 5
  · exact absurd rfl hj
  · simpa [Lx] using ex 7
  · simpa [Lx] using ex 8
  · simpa [Ly] using ey 5

lemma Lx_e0 (K : Type) [Field K] : Lx K ![1, 0, 0, 0, 0, 0, 0, 0, 0] = ![0, 1, 0, 0, 0, 0, 0, 0, 0] := by
  funext j; fin_cases j <;> simp [Lx]

lemma Ly_e0 (K : Type) [Field K] : Ly K ![1, 0, 0, 0, 0, 0, 0, 0, 0] = ![0, 0, 0, 0, 0, 0, 1, 0, 0] := by
  funext j; fin_cases j <;> simp [Ly]

lemma e0sum {K Q : Type} [Field K] [Ring Q] [Algebra K Q] (X Y : Q) :
    ∑ i, (![1, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 9 → K) i • Mg X Y i = 1 := by
  simp [Fin.sum_univ_succ, Mg]

theorem sol : type_of% @OMA.S_mo_446769.main := by
  intro K _ h2 x y I
  have hx : x = FreeAlgebra.ι K 0 := rfl
  have hy : y = FreeAlgebra.ι K 1 := rfl
  have rx : rho K x = Lx K := rho_x K
  have ry : rho K y = Ly K := rho_y K
  let π := RingCon.mkₐ K I.ringCon
  have memI : ∀ a, a ∈ I ↔ π a = 0 := by
    intro a
    conv_lhs => rw [← TwoSidedIdeal.ker_ringCon_mk' I]
    rw [TwoSidedIdeal.mem_ker]
    rfl
  have g1 : x * y - (-1 : K) • (y * x) ∈ I := TwoSidedIdeal.subset_span (by simp)
  have g2 : y * y + x * x * x ∈ I := TwoSidedIdeal.subset_span (by simp)
  have hyx : π y * π x = -(π x * π y) := by
    have := (memI _).1 g1
    simp only [map_sub, map_smul, map_mul, neg_smul, one_smul, sub_neg_eq_add] at this
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact this
  have hyy : π y * π y = -(π x * (π x * π x)) := by
    have := (memI _).1 g2
    simp only [map_add, map_mul] at this
    rw [eq_neg_iff_add_eq_zero, ← mul_assoc]; exact this
  have h2Q : ∀ z : I.ringCon.Quotient, z + z = 0 → z = 0 := by
    intro z hz
    have : (2 : K) • z = 0 := by rw [two_smul]; exact hz
    exact (smul_eq_zero.mp this).resolve_left h2
  have tab := tables (K := K) (π x) (π y) h2Q hyx hyy
  have step : ∀ a (w : Fin 9 → K), ∃ w' : Fin 9 → K,
      π a * ∑ i, w i • Mg (π x) (π y) i = ∑ i, w' i • Mg (π x) (π y) i := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      intro w
      refine ⟨r • w, ?_⟩
      rw [AlgHom.commutes, ← Algebra.smul_def, Finset.smul_sum]
      simp [smul_smul]
    | grade1 i =>
      intro w
      fin_cases i
      · exact ⟨_, (tab w).1⟩
      · exact ⟨_, (tab w).2⟩
    | mul a b ha hb =>
      intro w
      obtain ⟨w1, h1⟩ := hb w
      obtain ⟨w2, h2'⟩ := ha w1
      exact ⟨w2, by rw [map_mul, mul_assoc, h1, h2']⟩
    | add a b ha hb =>
      intro w
      obtain ⟨w1, h1⟩ := ha w
      obtain ⟨w2, h2'⟩ := hb w
      exact ⟨w1 + w2, by rw [map_add, add_mul, h1, h2']; simp [add_smul, Finset.sum_add_distrib]⟩
  have NF : ∀ b, ∃ w : Fin 9 → K, π b = ∑ i, w i • Mg (π x) (π y) i := by
    intro b
    obtain ⟨w, hw⟩ := step b ![1, 0, 0, 0, 0, 0, 0, 0, 0]
    rw [e0sum, mul_one] at hw
    exact ⟨w, hw⟩
  have piMg : ∀ i, π (Mg x y i) = Mg (π x) (π y) i := by
    intro i; fin_cases i <;> simp [Mg]
  have rhoMg : ∀ i, rho K (Mg x y i) = Mg (Lx K) (Ly K) i := by
    intro i; fin_cases i <;> simp [Mg, rx, ry]
  have ker : ∀ a ∈ I, rho K a = 0 := fun a ha => (TwoSidedIdeal.mem_ker _).1 (I_le_ker K h2 ha)
  have repr : ∀ c, ∃ w : Fin 9 → K, π c = ∑ i, w i • Mg (π x) (π y) i ∧
      rho K c = ∑ i, w i • Mg (Lx K) (Ly K) i := by
    intro c
    obtain ⟨w, hw⟩ := NF c
    refine ⟨w, hw, ?_⟩
    have hm : c - ∑ i, w i • Mg x y i ∈ I := by
      rw [memI, map_sub, map_sum]; simp only [map_smul, piMg, hw, sub_self]
    have := ker _ hm
    rw [map_sub, map_sum, sub_eq_zero] at this
    rw [this]; simp only [map_smul, rhoMg]
  have wordV : ∀ l : List (Fin 2), ∃ w : Fin 9 → K, VV K l.length w ∧
      π (word K l) = ∑ i, w i • Mg (π x) (π y) i := by
    intro l
    induction l with
    | nil => exact ⟨![1, 0, 0, 0, 0, 0, 0, 0, 0], fun i h => absurd h (Nat.not_lt_zero _),
        by rw [e0sum]; simp [word]⟩
    | cons a l ih =>
      obtain ⟨w, hv, hw⟩ := ih
      rw [word_cons, map_mul, hw]
      fin_cases a
      · exact ⟨_, Lx_V K _ w hv, (tab w).1⟩
      · exact ⟨_, Ly_V K _ w hv, (tab w).2⟩
  have J6 : ∀ a ∈ Jpow K 6, a ∈ I := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨l, hl, rfl⟩ := hz
      obtain ⟨w, hv, hw⟩ := wordV l
      rw [memI, hw]
      have : w = 0 := by
        funext i; apply hv; fin_cases i <;> simp [deg] <;> omega
      simp [this]
    | zero => exact I.zero_mem
    | add u v _ _ hu hv => exact I.add_mem hu hv
    | smul r u _ hu => rw [Algebra.smul_def]; exact I.mul_mem_left _ _ hu
  have xJ : x ∈ Jpow K 1 := Submodule.subset_span ⟨[0], by simp, by simp [word, hx]⟩
  have yJ : y ∈ Jpow K 1 := Submodule.subset_span ⟨[1], by simp, by simp [word, hy]⟩
  have hbw : Mg x y 5 = word K [0, 0, 0, 0, 0] := by simp [word, Mg, hx]
  have bJ : ∀ j ∈ Jpow K 1, j * Mg x y 5 ∈ I ∧ Mg x y 5 * j ∈ I := by
    intro j hj
    rw [hbw]
    have a1 := mul_word_mem K [(0 : Fin 2), 0, 0, 0, 0] hj
    have a2 := word_mul_mem K [(0 : Fin 2), 0, 0, 0, 0] hj
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at a1 a2
    exact ⟨J6 _ a1, J6 _ a2⟩
  have smulI : ∀ (t : K) z, z ∈ I → t • z ∈ I := by
    intro t z hz; rw [Algebra.smul_def]; exact I.mul_mem_left _ _ hz
  have fin5 : ∀ (w : Fin 9 → K), (∀ j, j ≠ 5 → w j = 0) → ∀ c, π c = ∑ i, w i • Mg (π x) (π y) i →
      c - w 5 • Mg x y 5 ∈ I := by
    intro w hz c hc
    rw [memI, map_sub, map_smul, piMg, hc, sub_eq_zero]
    exact Finset.sum_eq_single 5 (fun j _ hj => by rw [hz j hj, zero_smul]) (by simp)
  refine ⟨?_, J6, Mg x y 5, ?_, ?_, ?_⟩
  · intro a ha
    have hsub : {x * y - (-1 : K) • (y * x), y * y + x * x * x} ⊆ (J2 K : Set _) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rw [SetLike.mem_coe, mem_J2]
      rcases hz with rfl | rfl
      · exact Submodule.sub_mem _ (Submodule.subset_span ⟨[0, 1], by simp, by simp [word, hx, hy]⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨[1, 0], by simp, by simp [word, hx, hy]⟩))
      · exact Submodule.add_mem _ (Submodule.subset_span ⟨[1, 1], by simp, by simp [word, hx, hy]⟩)
          (Submodule.subset_span ⟨[0, 0, 0], by simp, by simp [word, hx, mul_assoc]⟩)
    exact (mem_J2 K a).1 (TwoSidedIdeal.span_le.2 hsub ha)
  · intro hb
    have h0 := LinearMap.congr_fun (ker _ hb) ![1, 0, 0, 0, 0, 0, 0, 0, 0]
    have h5 := congrFun h0 5
    rw [rhoMg] at h5
    simp [Mg, Lx] at h5
  · intro c
    constructor
    · intro h
      obtain ⟨w, hπ, hρ⟩ := repr c
      have e1 := LinearMap.congr_fun (ker _ (h x xJ)) ![1, 0, 0, 0, 0, 0, 0, 0, 0]
      have e2 := LinearMap.congr_fun (ker _ (h y yJ)) ![1, 0, 0, 0, 0, 0, 0, 0, 0]
      rw [map_mul, rx, hρ, Module.End.mul_apply, coord] at e1
      rw [map_mul, ry, hρ, Module.End.mul_apply, coord] at e2
      exact ⟨w 5, fin5 w (coordL K w e1 e2) c hπ⟩
    · rintro ⟨t, ht⟩ j hj
      have : j * c = j * (c - t • Mg x y 5) + t • (j * Mg x y 5) := by
        rw [mul_sub, mul_smul_comm]; abel
      rw [this]
      exact I.add_mem (I.mul_mem_left _ _ ht) (smulI _ _ (bJ j hj).1)
  · intro c
    constructor
    · intro h
      obtain ⟨w, hπ, hρ⟩ := repr c
      have e1 := LinearMap.congr_fun (ker _ (h x xJ)) ![1, 0, 0, 0, 0, 0, 0, 0, 0]
      have e2 := LinearMap.congr_fun (ker _ (h y yJ)) ![1, 0, 0, 0, 0, 0, 0, 0, 0]
      rw [map_mul, rx, hρ, Module.End.mul_apply, Lx_e0] at e1
      rw [map_mul, ry, hρ, Module.End.mul_apply, Ly_e0] at e2
      exact ⟨w 5, fin5 w (coordR K w e1 e2) c hπ⟩
    · rintro ⟨t, ht⟩ j hj
      have : c * j = (c - t • Mg x y 5) * j + t • (Mg x y 5 * j) := by
        rw [sub_mul, smul_mul_assoc]; abel
      rw [this]
      exact I.add_mem (I.mul_mem_right _ _ ht) (smulI _ _ (bJ j hj).2)

end OMA.X149W3

theorem OMA.solution : type_of% @OMA.S_mo_446769.main := OMA.X149W3.sol
