import OMAStatements.S_mo_283135
import Mathlib

-- Problem: mo-283135
-- Upstream: https://mathoverflow.net/questions/283135
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_283135
open OMA.S_mo_283135 Finset
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
abbrev row (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℚ) (i : Fin n) :=
  ∑ j, (A i j : ℚ) * x j

lemma form (x : Fin n → ℚ) :
    symmForm A d x = ∑ i, (d i : ℚ) * x i * row A x i := by
  unfold symmForm row
  simp only [mul_sum, Int.cast_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def edge (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (u y : Fin n → ℚ) (i j : Fin n) :=
  -((d i * A i j : ℤ) : ℚ) * u i * u j * (y i - y j)^2

lemma energy (s : IsSymmetrizable A d) (u y : Fin n → ℚ) :
    2 * symmForm A d (fun i => u i * y i) =
    2 * (∑ i, (d i : ℚ) * u i * y i ^ 2 * row A u i) +
    ∑ i, ∑ j, edge A d u y i j := by
  let f := fun i j => (d i : ℚ) * u i * y i ^ 2 * ((A i j : ℚ) * u j)
  have he : (∑ i, (d i : ℚ) * u i * y i ^ 2 * row A u i) = ∑ i, ∑ j, f i j := by
    simp only [row, mul_sum, f]
  rw [he, two_mul (∑ i, ∑ j, f i j)]
  conv_rhs => lhs; lhs; rw [sum_comm]
  simp only [symmForm, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have h := congrArg (fun z : ℤ => (z : ℚ)) (s.2 j i)
  simp only [Int.cast_mul] at h
  simp only [edge, f, Int.cast_mul]
  linear_combination -(u j * y j ^ 2 * u i) * h

lemma ep (g : IsGCM A) (s : IsSymmetrizable A d) {u : Fin n → ℚ}
    (p : ∀ i, 0 < u i) (y : Fin n → ℚ) (i j : Fin n) :
    0 ≤ edge A d u y i j := by
  by_cases e : i = j
  · simp [edge, e]
  have h : (d i * A i j : ℤ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (s.1 i).le (g.2.1 i j e)
  unfold edge
  have hh : 0 ≤ -((d i * A i j : ℤ) : ℚ) := neg_nonneg.mpr (by exact_mod_cast h)
  exact mul_nonneg (mul_nonneg (mul_nonneg hh (p i).le) (p j).le) (sq_nonneg _)

lemma ratio {u : Fin n → ℚ} (p : ∀ i, 0 < u i) (x : Fin n → ℚ) :
    ∃ y : Fin n → ℚ, x = fun i => u i * y i :=
  ⟨fun i => x i / u i, funext fun i => (mul_div_cancel₀ _ (p i).ne').symm⟩

lemma finitePos (g : IsGCM A) (s : IsSymmetrizable A d) (a : IsFiniteGCM A)
    (x : Fin n → ℚ) (hx : ∃ i, x i ≠ 0) : 0 < symmForm A d x := by
  obtain ⟨u,p,r⟩ := a
  obtain ⟨y,rfl⟩ := ratio p x
  obtain ⟨i,hi⟩ := hx
  have hy : y i ≠ 0 := right_ne_zero_of_mul hi
  have h : 0 < ∑ j, (d j : ℚ) * u j * y j ^ 2 * row A u j := by
    refine sum_pos' (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by exact_mod_cast (s.1 j).le)
        (p j).le) (sq_nonneg _)) (r j).le
    · exact mul_pos (mul_pos (mul_pos (by exact_mod_cast s.1 i) (p i))
        (sq_pos_of_ne_zero hy)) (r i)
  have he : 0 ≤ ∑ j, ∑ k, edge A d u y j k :=
    sum_nonneg fun j _ => sum_nonneg fun k _ => ep g s p y j k
  linarith [energy s u y]

lemma affEnergy (s : IsSymmetrizable A d) {u : Fin n → ℚ}
    (r : ∀ i, row A u i = 0) (y : Fin n → ℚ) :
    2 * symmForm A d (fun i => u i * y i) = ∑ i, ∑ j, edge A d u y i j := by
  rw [energy s]
  simp only [r, mul_zero, sum_const_zero, zero_add]

lemma affNonneg (g : IsGCM A) (s : IsSymmetrizable A d) (a : IsAffineGCM A)
    (x : Fin n → ℚ) : 0 ≤ symmForm A d x := by
  obtain ⟨u,p,r⟩ := a
  obtain ⟨y,rfl⟩ := ratio p x
  have he : 0 ≤ ∑ j, ∑ k, edge A d u y j k :=
    sum_nonneg fun j _ => sum_nonneg fun k _ => ep g s p y j k
  linarith [affEnergy s (u := u) r y]

lemma kernel (g : IsGCM A) (s : IsSymmetrizable A d) (a : IsIndecomposable A)
    (b : Fin n) {u : Fin n → ℚ} (p : ∀ i, 0 < u i) (r : ∀ i, row A u i = 0)
    (x : Fin n → ℚ) (hx : symmForm A d x = 0) : ∃ c : ℚ, ∀ i, x i = c * u i := by
  obtain ⟨y,rfl⟩ := ratio p x
  have h := affEnergy s r y
  rw [hx,mul_zero] at h
  have hh := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    sum_nonneg fun j _ => ep g s p y i j)).mp h.symm
  let S := univ.filter fun i => y i = y b
  have hu : S = univ := by
    by_contra hn
    obtain ⟨i,hi,j,hj,hij⟩ := a S ⟨b,by simp [S]⟩ hn
    have hz := (sum_eq_zero_iff_of_nonneg (fun k _ => ep g s p y i k)).mp
      (hh i (mem_univ _)) j (mem_univ _)
    have ne := (s.1 i).ne'
    have pi := (p i).ne'
    have pj := (p j).ne'
    simp [edge, ne, hij, pi, pj, sub_eq_zero] at hz
    exact hj (mem_filter.mpr ⟨mem_univ _, hz.symm.trans (mem_filter.mp hi).2⟩)
  refine ⟨y b, fun i => ?_⟩
  have hi : i ∈ S := hu.symm ▸ mem_univ i
  exact (mul_comm _ _).trans (congrArg (· * u i) (mem_filter.mp hi).2)

lemma zeroForm {x : Fin n → ℚ} (h : ∀ i, row A x i = 0) : symmForm A d x = 0 := by
  rw [form]
  simp only [h, mul_zero, sum_const_zero]

lemma scaled {x u : Fin n → ℚ} (r : ∀ i, row A u i = 0)
    (h : ∃ c : ℚ, ∀ i, x i = c * u i) (i : Fin n) : row A x i = 0 := by
  obtain ⟨c,hc⟩ := h
  rw [← mul_zero c, ← r i]
  unfold row
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [hc]; ring

lemma negForm [Nonempty (Fin n)] (s : IsSymmetrizable A d) (a : IsIndefiniteGCM A) :
    ∃ x, symmForm A d x < 0 := by
  obtain ⟨u,p,r⟩ := a
  refine ⟨u, ?_⟩
  rw [form]
  exact sum_neg (fun i _ => mul_neg_of_pos_of_neg
    (mul_pos (by exact_mod_cast s.1 i) (p i)) (r i)) univ_nonempty

lemma connected [NeZero n] (h : ∀ i j : Fin n, i.val + 1 = j.val → A i j ≠ 0)
    (s : ∀ i j, A i j = A j i) : IsIndecomposable A := by
  intro S hs hn
  by_contra! hh
  have allmem : ∀ i : Fin n, i ∈ S ↔ (0 : Fin n) ∈ S := by
    rintro ⟨i,hi⟩
    induction i with
    | zero => rfl
    | succ i ih =>
      let a : Fin n := ⟨i,by omega⟩
      let b : Fin n := ⟨i+1,hi⟩
      refine Iff.trans ?_ (ih a.isLt)
      constructor
      · intro hb
        by_contra ha
        exact h a b rfl ((s a b).trans (hh b hb a ha))
      · intro ha
        by_contra hb
        exact h a b rfl (hh a ha b hb)
  obtain ⟨i,hi⟩ := hs
  exact hn (eq_univ_of_forall fun j => (allmem j).mpr ((allmem i).mp hi))

lemma unitSym (h : ∀ i j, A i j = A j i) : IsSymmetrizable A (fun _ => 1) :=
  ⟨fun _ => by norm_num, fun i j => by simp only [one_mul]; exact h i j⟩

def dense (n k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then 2 else -((k : ℤ) + 3)

lemma denseSym (k : ℕ) (i j : Fin n) : dense n k i j = dense n k j i := by
  simp [dense, eq_comm]

lemma denseG (n k : ℕ) : IsGCM (dense n k) :=
  ⟨fun i => by simp [dense], fun i j h => by simp [dense,h],
   fun i j => by rw [denseSym k i j]⟩

lemma denseC [NeZero n] (k : ℕ) : IsIndecomposable (dense n k) := by
  apply connected _ (denseSym k)
  intro i j _
  unfold dense
  split <;> omega

lemma denseI (hn : 2 ≤ n) : Function.Injective (dense n) := by
  intro k l e
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M ⟨0,by omega⟩ ⟨1,by omega⟩) e
  simp [dense, Fin.ext_iff] at he
  omega

lemma denseNeg (hn : 2 ≤ n) (k : ℕ) : IsIndefiniteGCM (dense n k) := by
  refine ⟨fun _ => 1, fun _ => by norm_num, fun i => ?_⟩
  have h (j : Fin n) : (dense n k i j : ℚ) * 1 =
      (if i = j then (k : ℚ) + 5 else 0) - ((k : ℚ) + 3) := by
    unfold dense
    split <;> push_cast <;> ring
  simp only [h, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
  nlinarith [show (0 : ℚ) ≤ k by positivity]

def chain (n : ℕ) (t : ℤ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  (if i = j then 2 else 0) - (if i.val + 1 = j.val then 1 else 0) -
  (if j.val + 1 = i.val then 1 else 0) -
  (if i.val + 1 = n ∧ j.val = 0 then t else 0) -
  (if j.val + 1 = n ∧ i.val = 0 then t else 0)

lemma chainSym (t : ℤ) (i j : Fin n) : chain n t i j = chain n t j i := by
  unfold chain
  simp only [eq_comm (a := j) (b := i)]
  ring

lemma chainG {t : ℤ} (ht : 0 ≤ t) (hn : t ≠ 0 → 2 ≤ n) : IsGCM (chain n t) := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun i j => by rw [chainSym t i j]⟩
  · simp only [chain, if_true]
    split_ifs <;> omega
  · simp only [chain, if_neg h]
    split_ifs <;> omega

lemma chainC [NeZero n] {t : ℤ} (ht : 0 ≤ t) : IsIndecomposable (chain n t) := by
  apply connected _ (chainSym t)
  intro i j h
  unfold chain
  split_ifs <;> omega

lemma nextSum (x : Fin n → ℚ) (i : Fin n) :
    (∑ j : Fin n, if i.val + 1 = j.val then x j else 0) =
    if h : i.val + 1 < n then x ⟨_,h⟩ else 0 := by
  split
  next h =>
    rw [sum_eq_single (⟨_,h⟩ : Fin n)]
    · simp
    · intro j _ hj
      simp only [Ne, Fin.ext_iff] at hj
      exact if_neg (by omega)
    · simp
  next h => exact sum_eq_zero fun j _ => if_neg (by omega)

lemma prevSum (x : Fin n → ℚ) (i : Fin n) :
    (∑ j : Fin n, if j.val + 1 = i.val then x j else 0) =
    if 0 < i.val then x ⟨i.val-1,by omega⟩ else 0 := by
  split
  next h =>
    rw [sum_eq_single (⟨i.val-1,by omega⟩ : Fin n)]
    · exact if_pos (by dsimp; omega)
    · intro j _ hj
      simp only [Ne, Fin.ext_iff] at hj
      exact if_neg (by omega)
    · simp
  next h => exact sum_eq_zero fun j _ => if_neg (by omega)

lemma chainRow (t : ℤ) (x : Fin n → ℚ) (i : Fin n) :
    row (chain n t) x i = 2 * x i -
    (if h : i.val + 1 < n then x ⟨_,h⟩ else 0) -
    (if 0 < i.val then x ⟨i.val-1,by omega⟩ else 0) -
    (if i.val + 1 = n then (t : ℚ) * x ⟨0,by have := i.isLt; omega⟩ else 0) -
    (if i.val = 0 then (t : ℚ) * x ⟨n-1,by have := i.isLt; omega⟩ else 0) := by
  have ea (j : Fin n) : (i.val + 1 = n ∧ j.val = 0) ↔
      (j = ⟨0,by have := i.isLt; omega⟩ ∧ i.val + 1 = n) := by simp [Fin.ext_iff, and_comm]
  have eb (j : Fin n) : (j.val + 1 = n ∧ i.val = 0) ↔
      (j = ⟨n-1,by have := i.isLt; omega⟩ ∧ i.val = 0) := by simp only [Fin.ext_iff]; omega
  simp only [row, chain, ea, eb, Int.cast_sub, apply_ite Int.cast, Int.cast_ofNat,
    Int.cast_zero, Int.cast_one, sub_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib,
    sum_ite_eq, mem_univ, if_true, nextSum, prevSum, ite_and, sum_ite_eq']

lemma chainFinite (n : ℕ) : IsFiniteGCM (chain n 0) := by
  let x := fun i : Fin n => ((i.val : ℚ)+1) * ((n : ℚ)-i.val)
  refine ⟨x, fun i => mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast i.isLt)), fun i => ?_⟩
  change 0 < row (chain n 0) x i
  rw [chainRow]
  have a : (if h : i.val+1 < n then x ⟨_,h⟩ else 0) =
      ((i.val : ℚ)+2) * (n-i.val-1) := by
    split
    · simp only [x, Nat.cast_add, Nat.cast_one]; ring
    · have h : (n : ℚ) = i.val + 1 := by exact_mod_cast (show n = i.val + 1 by omega)
      rw [h]; ring
  have b : (if 0 < i.val then x ⟨i.val-1,by omega⟩ else 0) =
      (i.val : ℚ) * (n-i.val+1) := by
    split
    next h => simp only [x, Nat.cast_sub h, Nat.cast_one]; ring
    next h => simp [show i.val = 0 by omega]
  rw [a,b]
  simp [x]
  linarith

lemma chainAffine (n : ℕ) : IsAffineGCM (chain n 1) := by
  refine ⟨fun _ => 1, fun _ => by norm_num, fun i => ?_⟩
  change row (chain n 1) (fun _ => 1) i = 0
  rw [chainRow]
  split_ifs <;> first | omega | norm_num

lemma inv (P : Matrix (Fin n) (Fin n) ℤ → Prop)
    (h : ∀ (σ : Equiv.Perm (Fin n)) (B), P B → P (relabelMatrix σ B))
    (σ : Equiv.Perm (Fin n)) : P (relabelMatrix σ A) ↔ P A := by
  refine ⟨fun a => ?_, h σ A⟩
  have e : relabelMatrix σ.symm (relabelMatrix σ A) = A := by
    ext i j
    simp [relabelMatrix]
  exact e ▸ h σ.symm _ a

variable (σ : Equiv.Perm (Fin n))
lemma rg (A : Matrix (Fin n) (Fin n) ℤ) (g : IsGCM A) : IsGCM (relabelMatrix σ A) :=
  ⟨fun _ => g.1 _, fun _ _ h => g.2.1 _ _ (σ.injective.ne h), fun _ _ => g.2.2 _ _⟩

lemma rc (A : Matrix (Fin n) (Fin n) ℤ) (a : IsIndecomposable A) :
    IsIndecomposable (relabelMatrix σ A) := by
  intro S hs hn
  have h (i : Fin n) : σ i ∈ S.image σ ↔ i ∈ S := by simp
  have ne : S.image σ ≠ univ := by
    intro e
    exact hn (eq_univ_of_forall fun i => (h i).mp (by rw [e]; simp))
  obtain ⟨i,hi,j,hj,e⟩ := a _ (hs.image σ) ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hi
  obtain ⟨j,rfl⟩ := σ.surjective j
  exact ⟨i,(h i).mp hi,j,mt (h j).mpr hj,e⟩

lemma rr (P : ℚ → Prop) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∃ u : Fin n → ℚ, (∀ i, 0 < u i) ∧ ∀ i, P (row A u i)) :
    ∃ u : Fin n → ℚ, (∀ i, 0 < u i) ∧ ∀ i, P (row (relabelMatrix σ A) u i) := by
  obtain ⟨u,p,r⟩ := h
  refine ⟨fun i => u (σ i), fun i => p _, fun i => ?_⟩
  have e : row (relabelMatrix σ A) (fun j => u (σ j)) i = row A u (σ i) :=
    Equiv.sum_comp σ (fun j => (A (σ i) j : ℚ) * u j)
  rw [e]
  exact r _

lemma rh (A : Matrix (Fin n) (Fin n) ℤ) (h : IsHyperbolicGCM A) :
    IsHyperbolicGCM (relabelMatrix σ A) := by
  refine ⟨rg σ A h.1, rc σ A h.2.1, rr σ (· < 0) A h.2.2.1, ?_⟩
  intro m hm hn e
  exact h.2.2.2 m hm hn (e.trans σ.toEmbedding)

lemma exclusions [Nonempty (Fin n)] (g : IsGCM A) (s : IsSymmetrizable A d)
    (a : IsIndefiniteGCM A) : ¬ (IsFiniteGCM A ∨ IsAffineGCM A) := by
  obtain ⟨x,hx⟩ := negForm s a
  rintro (f|f)
  · have e : ∃ i, x i ≠ 0 := by
      by_contra! h
      simp [symmForm,h] at hx
    exact (finitePos g s f x e).not_ge hx.le
  · exact hx.not_ge (affNonneg g s f x)

lemma notHyp (hn : 3 ≤ n) (k : ℕ) : ¬ IsHyperbolicGCM (dense n k) := by
  intro h
  let e : Fin 2 ↪ Fin n := Fin.castLEEmb (by omega)
  have he : principalSubmatrix (dense n k) e = dense 2 k := by
    ext i j
    simp [principalSubmatrix,dense]
  have r := h.2.2.2 2 (by decide) (by omega) e
  rw [he] at r
  exact exclusions (denseG 2 k) (unitSym (denseSym k)) (denseNeg le_rfl k) (r (denseC k))

end OMA.Aux_mo_283135

open OMA.S_mo_283135 OMA.Aux_mo_283135

theorem OMA.solution : type_of% @OMA.S_mo_283135.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n A d hn g s
    let b : Fin n := ⟨0,hn⟩
    let _ : Nonempty (Fin n) := ⟨b⟩
    refine ⟨finitePos g s, ?_, negForm s, ?_,
      fun h => exclusions g s h.2 (.inl h.1), fun h => exclusions g s h.2 (.inr h.1)⟩
    · intro a c
      refine ⟨affNonneg g s a, ?_⟩
      obtain ⟨u,p,r⟩ := a
      refine ⟨u,p,fun x => ⟨kernel g s c b p r x,fun h => zeroForm (scaled r h)⟩,
        fun x => ⟨fun h => kernel g s c b p r x (zeroForm h), scaled r⟩⟩
    · rintro ⟨f,u,p,r⟩
      exact (finitePos g s f u ⟨b,(p b).ne'⟩).ne' (zeroForm r)
  · intro n hn
    let _ : NeZero n := ⟨by omega⟩
    exact ⟨chain n 0, _, chainG le_rfl (by simp), chainC le_rfl,
      unitSym (chainSym 0), chainFinite n⟩
  · intro n hn
    let _ : NeZero n := ⟨by omega⟩
    exact ⟨chain n 1, _, chainG zero_le_one (fun _ => hn), chainC zero_le_one,
      unitSym (chainSym 1), chainAffine n⟩
  · refine ⟨dense 2, denseI le_rfl, fun k =>
      ⟨⟨denseG 2 k,denseC k,denseNeg le_rfl k,?_⟩,⟨_,unitSym (denseSym k)⟩⟩⟩
    intro m hm hn e _
    have : m = 1 := by omega
    subst m
    left
    refine ⟨fun _ => 1, fun _ => by norm_num, fun i => ?_⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    norm_num [principalSubmatrix,dense]
  · intro n hn
    let _ : NeZero n := ⟨by omega⟩
    exact ⟨dense n,denseI (by omega),fun k =>
      ⟨denseG n k,denseC k,⟨_,unitSym (denseSym k)⟩,denseNeg (by omega) k,notHyp hn k⟩⟩
  · exact fun _ _ g => ⟨fun i => (g.1 i).le,g.2⟩
  · intro n hn
    let _ : NeZero n := ⟨by omega⟩
    let f : ℕ → Matrix (Fin n) (Fin n) ℤ := fun k _ _ => -((k : ℤ)+1)
    refine ⟨f,?_,fun k => ⟨⟨?_,?_,fun _ _ => Iff.rfl⟩,?_,⟨_,unitSym (fun _ _ => rfl)⟩,?_⟩⟩
    · intro k l e
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M 0 0) e
      simpa [f] using h
    · intro i
      unfold f
      omega
    · intro i j _
      unfold f
      omega
    · apply connected _ (fun _ _ => rfl)
      intro i j _
      unfold f
      omega
    · intro g
      have h := g.1 0
      unfold f at h
      omega
  · intro n σ A
    refine ⟨inv IsGCM rg σ, inv IsBorcherdsCartan ?_ σ, inv IsIndecomposable rc σ,
      inv (fun B => ∃ d, IsSymmetrizable B d) ?_ σ,
      inv IsFiniteGCM (fun τ => rr τ (0 < ·)) σ,
      inv IsAffineGCM (fun τ => rr τ (· = 0)) σ,
      inv IsIndefiniteGCM (fun τ => rr τ (· < 0)) σ,
      inv IsHyperbolicGCM rh σ⟩
    · intro τ B g
      exact ⟨fun _ => g.1 _, fun _ _ h => g.2.1 _ _ (τ.injective.ne h), fun _ _ => g.2.2 _ _⟩
    · rintro τ B ⟨d,p,s⟩
      exact ⟨fun i => d (τ i), fun _ => p _, fun _ _ => s _ _⟩
