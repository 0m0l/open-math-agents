import OMAStatements.S_oeis_a263321

-- Reduction oeis-a263321.R1: initial discriminators and structure of even moduli.
-- Credit: @kimihiro64

namespace OMA.R_oeis_a263321_R1

open OMA.S_oeis_a263321

private def f (k : ℕ) : ℕ := Nat.totient k * Nat.primeCounting (k ^ 2)

private def Good (n m : ℕ) : Prop :=
  0 < m ∧ Set.InjOn (fun k => f k % m) (Finset.Icc 1 n : Set ℕ)

private theorem leastLe {n m : ℕ} (h : Good n m) : a n ≤ m :=
  Nat.sInf_le h

private theorem goodAtLeast {n : ℕ} (h : 0 < a n) : Good n (a n) := by
  by_cases hne : {m : ℕ | Good n m}.Nonempty
  · exact Nat.sInf_mem hne
  · change 0 < sInf {m : ℕ | Good n m} at h
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty] at h
    omega

private theorem evenValue {k : ℕ} (hk : 1 ≤ k) : Even (f k) := by
  by_cases h : 2 < k
  · exact (Nat.totient_even h).mul_right _
  · interval_cases k <;> decide +kernel

private theorem doubleValue {k : ℕ} (hk : 1 ≤ k) : f k = 2 * (f k / 2) := by
  obtain ⟨d, hd⟩ := evenValue hk
  omega

private theorem firstOfMem {k n : ℕ} (hk : k ∈ (Finset.Icc 1 n : Set ℕ)) : 1 ≤ k :=
  (Finset.mem_Icc.mp hk).1

private theorem halves {n d : ℕ} (h : Good n (2*d)) :
    Set.InjOn (fun k : ℕ => (f k / 2) % d) (Finset.Icc 1 n : Set ℕ) := by
  intro x hx y hy hxy
  apply h.2 hx hy
  change f x ≡ f y [MOD 2*d]
  have hh : f x / 2 ≡ f y / 2 [MOD d] := hxy
  simpa only [← doubleValue (firstOfMem hx), ← doubleValue (firstOfMem hy)] using hh.mul_left' 2

private theorem occupancy {n d : ℕ} (h : Good n (2*d)) : n ≤ d := by
  have hd : 0 < d := by have := h.1; omega
  let g := fun k : ℕ => (f k / 2) % d
  have hsub : (Finset.Icc 1 n).image g ⊆ Finset.range d := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_iff.mpr (halves h), Finset.card_range, Nat.card_Icc] at hc
  omega

private theorem down {n d : ℕ} (h : Good n (2*d)) (ho : Odd d) : Good n d := by
  have hd : 0 < d := by have := h.1; omega
  refine ⟨hd, ?_⟩
  intro x hx y hy hxy
  apply halves h hx hy
  have hc : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun e => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr e))
  change f x ≡ f y [MOD d] at hxy
  rw [doubleValue (firstOfMem hx), doubleValue (firstOfMem hy)] at hxy
  exact Nat.ModEq.cancel_left_of_coprime hc.symm hxy

private theorem evenMinimum {n : ℕ} (hp : 0 < a n) (he : Even (a n)) :
    2*n ≤ a n ∧ 4 ∣ a n := by
  obtain ⟨d, hd⟩ := he
  have hd' : a n = 2*d := by omega
  have hg : Good n (2*d) := hd' ▸ goodAtLeast hp
  have hn := occupancy hg
  refine ⟨by omega, ?_⟩
  have hEven : Even d := by
    by_contra! h
    have hh := leastLe (down hg (Nat.not_even_iff_odd.mp h))
    omega
  obtain ⟨e, he⟩ := hEven
  exact ⟨e, by omega⟩

private def vtable (k : ℕ) : ℕ := [0,0,2,8,12,36,22,90][k]!
private def expected (n : ℕ) : ℕ := [0,1,3,5,7,11,13,16][n]!

private theorem values (k : ℕ) (hk : k ≤ 7) : f k = vtable k := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem tableInj (n : Fin 8) (hn : 0 < n.val) :
    ∀ x y : Fin 8, 1 ≤ x.val → x.val ≤ n.val → 1 ≤ y.val → y.val ≤ n.val →
      vtable x.val % expected n.val = vtable y.val % expected n.val → x.val = y.val := by
  have tab : ∀ n x y : Fin 8, 0 < n.val → 1 ≤ x.val → x.val ≤ n.val →
      1 ≤ y.val → y.val ≤ n.val →
      vtable x.val % expected n.val = vtable y.val % expected n.val → x.val = y.val := by
    decide +kernel
  exact fun x y => tab n x y hn

set_option maxRecDepth 8192 in
private theorem tableBad :
    ∀ (n : Fin 8) (m : Fin 16), 0 < n.val → 0 < m.val → m.val < expected n.val →
    ∃ x y : Fin 8, 1 ≤ x.val ∧ x.val ≤ n.val ∧ 1 ≤ y.val ∧ y.val ≤ n.val ∧
      x.val ≠ y.val ∧ vtable x.val % m.val = vtable y.val % m.val := by decide +kernel

private theorem init (n : ℕ) (hn : 0 < n) (hb : n ≤ 7) : a n = expected n := by
  have hpos : 0 < expected n := by interval_cases n <;> decide
  have hmax : expected n ≤ 16 := by interval_cases n <;> decide
  have hg : Good n (expected n) := by
    refine ⟨hpos, ?_⟩
    intro x hx y hy hxy
    obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp hx
    obtain ⟨hy1, hyn⟩ := Finset.mem_Icc.mp hy
    change f x % expected n = f y % expected n at hxy
    rw [values x (by omega), values y (by omega)] at hxy
    exact tableInj ⟨n, by omega⟩ hn ⟨x, by omega⟩ ⟨y, by omega⟩ hx1 hxn hy1 hyn hxy
  apply le_antisymm (leastLe hg)
  by_contra! h
  have hne : {m : ℕ | Good n m}.Nonempty := ⟨expected n, hg⟩
  have ham : Good n (a n) := Nat.sInf_mem hne
  obtain ⟨x, y, hx1, hxn, hy1, hyn, hne, he⟩ :=
    tableBad ⟨n, by omega⟩ ⟨a n, by omega⟩ hn ham.1 h
  change vtable x.val % a n = vtable y.val % a n at he
  rw [← values x.val (by omega), ← values y.val (by omega)] at he
  exact hne (ham.2 (Finset.mem_Icc.mpr ⟨hx1, hxn⟩) (Finset.mem_Icc.mpr ⟨hy1, hyn⟩) he)

def H1 : Prop := ∀ n : ℕ, 7 < n → a n ≤ n ^ 2

def H2 : Prop := ∀ n : ℕ, 7 < n → 0 < a n

def H3 : Prop := ∀ n : ℕ, 7 < n → 2*n ≤ a n → 4 ∣ a n → False

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a263321.main := by
  intro h1 h2 h3 n hn
  by_cases hb : n ≤ 7
  · rw [init n hn hb]
    interval_cases n <;> decide
  · have ht : 7 < n := by omega
    refine ⟨h1 n ht, ⟨?_, by omega⟩⟩
    intro he
    obtain ⟨hmin, hfour⟩ := evenMinimum (h2 n ht) he
    exact (h3 n ht hmin hfour).elim

end OMA.R_oeis_a263321_R1
