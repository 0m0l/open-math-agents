import OMAStatements.S_oeis_a088618

/-! A088618, the greedy odd sequence with composite suffix concatenations.
An omitted odd multiple of five is always available. For a number coprime
to ten, a permanent omission would need a prime suffix at every late stage. -/

namespace OMA.R_oeis_a088618_R1
open OMA.S_oeis_a088618

theorem suffix_eq (l : List ℕ) (m : ℕ) :
    catList (l ++ [m]) = cat (catList l) m := by
  simp [catList, List.foldl_append]

theorem five_divides {m : ℕ} (hm : 0 < m) (hd : 5 ∣ m) (v : ℕ) :
    5 ∣ cat v m := by
  have hlen : (Nat.digits 10 m).length ≠ 0 := by
    intro h
    exact Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne' (List.length_eq_zero_iff.mp h)
  have hpow : 5 ∣ 10^(Nat.digits 10 m).length :=
    dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self 10 hlen)
  exact dvd_add (dvd_mul_of_dvd_right hpow _) hd

private theorem large_five (l : List ℕ) {m : ℕ} (hm : 5 < m) (ho : Odd m)
    (hd : 5 ∣ m) (hn : m ∉ l) : m ∈ cands l := by
  refine ⟨ho,hn,?_⟩
  intro j _ prime
  rw [suffix_eq] at prime
  have h := prime.eq_one_or_self_of_dvd 5 (five_divides (by omega) hd _)
  unfold cat at h
  omega

theorem always_next (l : List ℕ) : (cands l).Nonempty := by
  let M := l.toFinset.sup id
  refine ⟨10*M+15,large_five l (by omega) ⟨5*M+7,by omega⟩ ⟨2*M+3,by omega⟩ ?_⟩
  intro h
  have le : 10*M+15 ≤ M := Finset.le_sup (f:=id) (List.mem_toFinset.mpr h)
  omega

theorem chosen (k : ℕ) : sInf (cands (terms k)) ∈ cands (terms k) :=
  Nat.sInf_mem (always_next _)

theorem size (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih]

theorem last_choice (k : ℕ) : a (k+1) = sInf (cands (terms k)) := by
  simp only [a, Nat.add_sub_cancel, terms]
  rw [List.getD_append_right _ _ _ _ (by rw [size])]
  simp [size]

theorem persists {k j m : ℕ} (hk : k ≤ j) (hm : m ∈ terms k) :
    m ∈ terms j := by
  induction j, hk using Nat.le_induction with
  | base => exact hm
  | succ j _ ih => exact List.mem_append_left _ ih

theorem appeared {k m : ℕ} (hm : m ∈ terms k) :
    ∃ n, 1 ≤ n ∧ n ≤ k ∧ a n = m := by
  induction k with
  | zero => simp [terms] at hm
  | succ k ih =>
    rw [terms,List.mem_append] at hm
    rcases hm with h|h
    · obtain ⟨n,hn,hk,ha⟩ := ih h
      exact ⟨n,hn,by omega,ha⟩
    · have he : m = sInf (cands (terms k)) := by simpa using h
      exact ⟨k+1,by omega,le_rfl,(last_choice k).trans he.symm⟩

private theorem choices_injective : Function.Injective (fun k => sInf (cands (terms k))) := by
  have separate : ∀ i j : ℕ, i < j → sInf (cands (terms i)) ≠ sInf (cands (terms j)) := by
    intro i j h eq
    have mem : sInf (cands (terms i)) ∈ terms (i+1) := by simp [terms]
    exact (chosen j).2.1 (eq ▸ persists (by omega : i+1 ≤ j) mem)
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (separate i j h eq)
  · exact h
  · exact False.elim (separate j i h eq.symm)

/-- The sequence can always continue. Odd multiples of five appear by
half their value, rounded up; every n-th term is at most 10n−5. -/
def H1 : Prop := (∀ k : ℕ, (cands (terms k)).Nonempty) ∧
  (∀ k : ℕ, a (k+1) ≤ 10*k+5) ∧
  ∀ m : ℕ, Odd m → 5 ∣ m → ∃ n, 1 ≤ n ∧ n ≤ m/2+1 ∧ a n = m

/-- For each other odd target, arbitrarily late prefixes have either
already used it or can append it without creating a prime suffix. -/
def H2 : Prop := ∀ m : ℕ, Odd m → ¬ 5 ∣ m → ∀ K : ℕ, ∃ k ≥ K,
  m ∈ terms k ∨ ∀ j < (terms k).length, ¬ (catList ((terms k).drop j ++ [m])).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088618.main := by
  rintro ⟨next,_,multiples⟩ windows
  refine ⟨next,?_⟩
  intro m odd
  by_cases hd : 5 ∣ m
  · obtain ⟨n,hn,_,ha⟩ := multiples m odd hd
    exact ⟨n,hn,ha⟩
  obtain ⟨K,hK⟩ := Filter.tendsto_atTop_atTop.mp choices_injective.nat_tendsto_atTop (m+1)
  obtain ⟨k,hk,found|safe⟩ := windows m odd hd K
  · obtain ⟨n,hn,_,ha⟩ := appeared found
    exact ⟨n,hn,ha⟩
  by_cases found : m ∈ terms k
  · obtain ⟨n,hn,_,ha⟩ := appeared found
    exact ⟨n,hn,ha⟩
  have mem : m ∈ cands (terms k) := ⟨odd,found,safe⟩
  have le := Nat.sInf_le mem
  have gt := hK k hk
  omega

end OMA.R_oeis_a088618_R1
