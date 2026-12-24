import OMAStatements.S_mo_514708

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_514708_R1

/-- If all but at most one digit agree, prime rotations suffice. The exceptional
position may itself contain the repeated digit. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    (∃ a b i j : ℕ, Nat.digits 10 p = List.replicate i a ++ b :: List.replicate j a) →
    (∀ k : ℕ, (Nat.ofDigits 10 ((Nat.digits 10 p).rotate k)).Prime) →
    OMA.S_mo_514708.Permutable p

/-- There are infinitely many prime decimal repunits, written as lists of ones. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ ∃ n : ℕ, p = Nat.ofDigits 10 (List.replicate n 1)}.Infinite

private theorem rotate_exception_to_front {a b m : ℕ} {l : List ℕ}
    (h : l.Perm (b :: List.replicate m a)) :
    List.IsRotated l (b :: List.replicate m a) := by
  have hb : b ∈ l := h.mem_iff.mpr (by simp)
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hb
  have hr : List.IsRotated (u ++ b :: v) (b :: (v ++ u)) := by
    exact List.isRotated_append (l := u) (l' := b :: v)
  have hp : (b :: (v ++ u)).Perm (b :: List.replicate m a) := hr.perm.symm.trans h
  have ht : (v ++ u).Perm (List.replicate m a) := List.Perm.cons_inv hp
  have he : v ++ u = List.replicate m a := by
    have hm : (v ++ u).length = m := by simpa using ht.length_eq
    rw [← hm]
    apply List.eq_replicate_length.mpr
    intro x hx
    have hmem := ht.mem_iff.mp hx
    simp at hmem
    exact hmem.2
  simpa only [he] using hr

/-- With one designated position, moving it to the front makes the list fully determined. -/
theorem h1_proof : H1 := by
  intro p hp hshape hrot
  refine ⟨hp, ?_⟩
  intro l hl
  obtain ⟨a, b, i, j, hd⟩ := hshape
  have hr : List.IsRotated (Nat.digits 10 p) (b :: List.replicate (j + i) a) := by
    rw [hd, List.replicate_add]
    exact List.isRotated_append (l := List.replicate i a) (l' := b :: List.replicate j a)
  have hlr := rotate_exception_to_front (hl.trans hr.perm)
  obtain ⟨k, hk⟩ := hr.trans hlr.symm
  rw [← hk]
  exact hrot k

/-- A prime repunit satisfies the shape and rotation tests, so the infinite set
from the second hypothesis is contained in the set of permutable primes. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_514708.main := by
  intro h1 h2
  apply h2.mono
  intro p hp
  change p.Prime ∧ (∃ n : ℕ, p = Nat.ofDigits 10 (List.replicate n 1)) at hp
  obtain ⟨hp, n, hn⟩ := hp
  have hd : Nat.digits 10 p = List.replicate n 1 := by
    rw [hn]
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      have he : d = 1 := (List.mem_replicate.mp hd).2
      subst d
      decide
    · intro hne
      have he := (List.mem_replicate.mp (List.getLast_mem hne)).2
      rw [he]
      decide
  apply h1 p hp
  · cases n with
    | zero =>
      have hz : p = 0 := by simpa using hn
      exact (hp.ne_zero hz).elim
    | succ n =>
      exact ⟨1, 1, 0, n, by simpa only [List.replicate_succ, List.replicate_zero, List.nil_append] using hd⟩
  · intro k
    rw [hd, List.rotate_replicate, ← hn]
    exact hp

end OMA.R_mo_514708_R1
