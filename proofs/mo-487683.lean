import OMAStatements.S_mo_487683
import Mathlib

-- G16 consists of the 128 products c^b6 a0^b0 ... a5^b5 (a_i: left translation by e_i, c: by -1):
-- this set is closed under left multiplication by the generators, and a decoder reading the
-- images of e_0, ..., e_3 shows that the 128 products are distinct.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_487683
open OMA.S_mo_487683

/-- Inverse of a loop element: `1` and `-1` are their own inverses, `(±e_i)^(-1) = ∓e_i`. -/
def uinv (u : Bool × Fin 8) : Bool × Fin 8 := if u.2 = 7 then u else (!u.1, u.2)

lemma inv_left : ∀ u p, loopMul (uinv u) (loopMul u p) = p := by decide

lemma inv_right : ∀ u p, loopMul u (loopMul (uinv u) p) = p := by decide

/-- The left translation by `u` as a permutation of `M`. -/
def lt (u : Bool × Fin 8) : Equiv.Perm (Bool × Fin 8) :=
  ⟨loopMul u, loopMul (uinv u), inv_left u, inv_right u⟩

/-- Left translation by `e_i`. -/
def a (i : Fin 8) : Equiv.Perm (Bool × Fin 8) := lt (false, i)

/-- Left translation by `-1`. -/
def c : Equiv.Perm (Bool × Fin 8) := lt (true, 7)

/-- `σ` if bit `k` of `n` is set, else `1`. -/
def bit (n k : ℕ) (σ : Equiv.Perm (Bool × Fin 8)) : Equiv.Perm (Bool × Fin 8) :=
  if n / 2 ^ k % 2 = 1 then σ else 1

/-- The element `c^b6 * a0^b0 * ... * a5^b5` coded by the bits of `n`. -/
def F (n : ℕ) : Equiv.Perm (Bool × Fin 8) :=
  bit n 6 c * bit n 0 (a 0) * bit n 1 (a 1) * bit n 2 (a 2) * bit n 3 (a 3) * bit n 4 (a 4) *
    bit n 5 (a 5)

/-- Numeric code of a loop element. -/
def code (p : Bool × Fin 8) : ℕ := (if p.1 then 8 else 0) + p.2.val

/-- Codes of the images of `e_0, e_1, e_2, e_3` under `F n`, for `n < 128`. -/
def keys : List ℕ := [291, 62313, 48960, 6239, 60661, 11660, 21142, 50874, 6367, 14152, 62441, 35115, 50746, 55966, 11532, 25853, 53918, 18098, 58485, 9484, 16200, 38999, 2467, 64489, 44292, 58613, 52922, 53790, 29665, 2339, 4191, 16328, 20026, 21150, 42252, 60669, 6231, 14272, 62305, 35235, 25845, 42380, 55958, 20154, 427, 62433, 49096, 6359, 64481, 33059, 39007, 47048, 44428, 58493, 52786, 53910, 46920, 4183, 33187, 29673, 53782, 17978, 58621, 9604, 35243, 31713, 14280, 37079, 25725, 42244, 55838, 20018, 36951, 49088, 31585, 419, 20146, 21014, 42372, 60533, 23062, 52794, 27901, 44420, 47040, 4319, 33067, 29537, 9612, 27773, 17970, 23190, 64361, 33195, 39127, 46912, 50866, 55830, 11652, 25717, 37087, 48968, 31721, 299, 60541, 11524, 21022, 50738, 35107, 31593, 14144, 36959, 29545, 2475, 4311, 16192, 9476, 27893, 18106, 23070, 16320, 39135, 2347, 64353, 23198, 52914, 27765, 44300]

/-- The values of a permutation on `e_0, e_1, e_2, e_3`, packed into one number. -/
def key (σ : Equiv.Perm (Bool × Fin 8)) : ℕ :=
  4096 * code (σ (false, 0)) + 256 * code (σ (false, 1)) + 16 * code (σ (false, 2)) +
    code (σ (false, 3))

/-- Decoder: recovers `n` from `F n`. -/
def dec (σ : Equiv.Perm (Bool × Fin 8)) : ℕ := keys.idxOf (key σ)

/-- The 8 elements `+e_j` of `M`. -/
def pos : List (Bool × Fin 8) :=
  [(false, 0), (false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6), (false, 7)]

lemma mem_pos : ∀ j : Fin 8, (false, j) ∈ pos := by decide

/-- Boolean test that two permutations agree on the `+e_j`. -/
def peq8 (σ τ : Equiv.Perm (Bool × Fin 8)) : Bool := pos.all fun p => σ p == τ p

lemma c_comm_lt : ∀ u, c * lt u = lt u * c := by decide

lemma comm_lt (u : Bool × Fin 8) : Commute c (lt u) := c_comm_lt u

lemma comm_bit (n k : ℕ) {σ : Equiv.Perm (Bool × Fin 8)} (h : Commute c σ) :
    Commute c (bit n k σ) := by
  unfold bit; split_ifs
  · exact h
  · exact Commute.one_right c

lemma comm_F (n : ℕ) : Commute c (F n) := by
  unfold F
  exact ((((((comm_bit n 6 (comm_lt _)).mul_right (comm_bit n 0 (comm_lt _))).mul_right
    (comm_bit n 1 (comm_lt _))).mul_right (comm_bit n 2 (comm_lt _))).mul_right
    (comm_bit n 3 (comm_lt _))).mul_right (comm_bit n 4 (comm_lt _))).mul_right
    (comm_bit n 5 (comm_lt _))

lemma c_pos : ∀ j : Fin 8, c (false, j) = (true, j) := by decide

/-- Two permutations commuting with `c` that agree on the `+e_j` are equal. -/
lemma eq_of_pos {σ τ : Equiv.Perm (Bool × Fin 8)} (hσ : Commute c σ) (hτ : Commute c τ)
    (h : peq8 σ τ = true) : σ = τ := by
  have h' : (pos.all fun p => σ p == τ p) = true := h
  have hp : ∀ j : Fin 8, σ (false, j) = τ (false, j) := fun j => by
    simpa using List.all_eq_true.mp h' (false, j) (mem_pos j)
  refine Equiv.ext fun ⟨b, j⟩ => ?_
  cases b
  · exact hp j
  · have e1 : σ (c (false, j)) = c (σ (false, j)) := by
      change (σ * c) (false, j) = (c * σ) (false, j)
      rw [hσ.eq]
    have e2 : τ (c (false, j)) = c (τ (false, j)) := by
      change (τ * c) (false, j) = (c * τ) (false, j)
      rw [hτ.eq]
    rw [← c_pos j, e1, e2, hp j]

lemma of_blocks {f : ℕ → Bool} {B K : ℕ} (hB : 0 < B)
    (h : ∀ k < K, ((List.range B).all fun n => f (n + B * k)) = true) {x : ℕ} (hx : x < B * K) :
    f x = true := by
  have hk : x / B < K := (Nat.div_lt_iff_lt_mul hB).2 (by rw [Nat.mul_comm]; exact hx)
  have := List.all_eq_true.mp (h (x / B) hk) (x % B) (List.mem_range.mpr (Nat.mod_lt _ hB))
  rwa [Nat.mod_add_div] at this

lemma dec_F (x : Fin 128) : dec (F x.val) = x.val := by
  have h : ∀ k < 4, ((List.range 32).all fun n => dec (F (n + 32 * k)) == (n + 32 * k)) = true := by
    decide +kernel
  simpa using (of_blocks (f := fun m => dec (F m) == m) (B := 32) (K := 4) (by norm_num) h
    (by have := x.isLt; omega))

private abbrev gens : List (Equiv.Perm (Bool × Fin 8)) := [a 0, a 1, a 2, a 3, a 4, a 5, a 6, c]

lemma stepAll : ∀ g ∈ gens, ∀ k < 4, ((List.range 32).all fun n =>
    peq8 (g * F (n + 32 * k)) (F (dec (g * F (n + 32 * k)) % 128))) = true := by
  intro g hg k hk
  simp only [gens, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases k <;>
    decide +kernel

lemma step_g (g : Equiv.Perm (Bool × Fin 8)) (hg : Commute c g) (hm : g ∈ gens) (x : Fin 128) :
    g * F x.val = F (dec (g * F x.val) % 128) :=
  eq_of_pos (hg.mul_right (comm_F _)) (comm_F _)
    (of_blocks (f := fun m => peq8 (g * F m) (F (dec (g * F m) % 128))) (B := 32) (K := 4)
      (by norm_num) (stepAll g hm) (by have := x.isLt; omega))

lemma a7_one : a 7 = 1 := by decide

lemma cA (k : Fin 8) (n : ℕ) : Commute c (a k * F n) := (comm_lt _).mul_right (comm_F n)

lemma step_a (j : Fin 8) (x : Fin 128) : a j * F x.val = F (dec (a j * F x.val) % 128) := by
  fin_cases j
  · exact step_g _ (comm_lt _) (by simp [gens, a]) x
  · exact step_g _ (comm_lt _) (by simp [gens, a]) x
  · exact step_g _ (comm_lt _) (by simp [gens, a]) x
  · exact step_g _ (comm_lt _) (by simp [gens, a]) x
  · exact step_g _ (comm_lt _) (by simp [gens, a]) x
  · exact step_g _ (comm_lt _) (by simp [gens, a]) x
  · exact step_g _ (comm_lt _) (by simp [gens, a]) x
  · show a 7 * F x.val = F (dec (a 7 * F x.val) % 128)
    rw [a7_one, one_mul, dec_F, Nat.mod_eq_of_lt x.isLt]

lemma step_c (x : Fin 128) : c * F x.val = F (dec (c * F x.val) % 128) :=
  step_g _ (Commute.refl c) (by simp [gens]) x

lemma lt_true : ∀ j : Fin 8, lt (true, j) = c * a j := by decide

lemma lt_false (j : Fin 8) : lt (false, j) = a j := rfl

/-- Left multiplication by a generator keeps the set of the `F n`. -/
lemma step (u : Bool × Fin 8) (x : Fin 128) : ∃ y : Fin 128, F y.val = lt u * F x.val := by
  obtain ⟨b, j⟩ := u
  have hw : dec (a j * F x.val) % 128 < 128 := Nat.mod_lt _ (by norm_num)
  cases b
  · exact ⟨⟨_, hw⟩, by rw [lt_false]; exact (step_a j x).symm⟩
  · refine ⟨⟨dec (c * F (dec (a j * F x.val) % 128)) % 128, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    calc F (dec (c * F (dec (a j * F x.val) % 128)) % 128)
        = c * F (dec (a j * F x.val) % 128) := (step_c ⟨_, hw⟩).symm
      _ = c * (a j * F x.val) := by rw [← step_a j x]
      _ = lt (true, j) * F x.val := by rw [lt_true, mul_assoc]

lemma F_zero : F 0 = 1 := by decide

lemma lt_inv (u : Bool × Fin 8) : (lt u)⁻¹ = lt (uinv u) := Equiv.ext fun _ => rfl

lemma lt_mem (u : Bool × Fin 8) : lt u ∈ G16 :=
  Subgroup.subset_closure ⟨u, fun _ => rfl⟩

lemma bit_mem (n k : ℕ) {σ : Equiv.Perm (Bool × Fin 8)} (h : σ ∈ G16) : bit n k σ ∈ G16 := by
  unfold bit; split_ifs
  · exact h
  · exact G16.one_mem

lemma F_mem (n : ℕ) : F n ∈ G16 := by
  unfold F
  refine G16.mul_mem (G16.mul_mem (G16.mul_mem (G16.mul_mem (G16.mul_mem (G16.mul_mem ?_ ?_) ?_)
    ?_) ?_) ?_) ?_ <;> exact bit_mem _ _ (lt_mem _)

/-- The elements of `G16` are exactly the 128 elements `F n`, `n < 128`. -/
lemma G16_eq : (G16 : Set (Equiv.Perm (Bool × Fin 8))) = Set.range fun x : Fin 128 => F x.val := by
  apply Set.Subset.antisymm
  · intro σ hσ
    refine Subgroup.closure_induction_left (p := fun x _ => x ∈ Set.range fun x : Fin 128 => F x.val)
      ⟨0, F_zero⟩ ?_ ?_ hσ
    · rintro x ⟨u, hu⟩ y _ ⟨z, rfl⟩
      have hx : x = lt u := Equiv.ext hu
      subst hx
      exact step u z
    · rintro x ⟨u, hu⟩ y _ ⟨z, rfl⟩
      have hx : x = lt u := Equiv.ext hu
      subst hx
      rw [lt_inv]
      exact step (uinv u) z
  · rintro _ ⟨x, rfl⟩
    exact F_mem x.val

theorem solution : Nat.card G16 = 128 := by
  have hinj : Function.Injective fun x : Fin 128 => F x.val := by
    intro x y h
    have h' := congrArg dec h
    simp only [dec_F] at h'
    exact Fin.ext h'
  calc Nat.card G16 = Nat.card (Set.range fun x : Fin 128 => F x.val) :=
        Nat.card_congr (Equiv.setCongr G16_eq)
    _ = Nat.card (Fin 128) := Nat.card_range_of_injective hinj
    _ = 128 := Nat.card_fin 128

end OMA.P_mo_487683

theorem OMA.solution : type_of% @OMA.S_mo_487683.main := OMA.P_mo_487683.solution
