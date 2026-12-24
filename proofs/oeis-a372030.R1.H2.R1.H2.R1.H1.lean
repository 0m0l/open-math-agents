import OMAReductions.R_oeis_a372030_R1_H2_R1_H2_R1
import Mathlib

/-!
# Arbitrarily large multiples of eight in A372030

Suppose no sufficiently large multiple of eight occurs. If two residue
classes are filled to H levels above the starting maximum in a late
block of L pairs, set z = L - 2H + 1. No third parent class can reach
level z, since that would cost z more positions in this block.
Consequently the required entries above z must alternate between
the two classes in increasing order. Four consecutive selected entries
cannot fit in an aligned group of four parents.

The key is to apply the same bound recursively to the first part of the
block, where both classes already reach level z. This yields
53H ≤ 20L + 12000. Compressing the nonmultiples then gives an injective
rank function g with 100 g(n) ≤ 133 n + D.

For a contradiction, use pairs of indices i and 2i with i below 512N
and 2-adic valuation in {0, 2, 4, 6, 8}. There are 341N such disjoint
pairs and the parent indices have mean 256N. The recurrence and upper
bound give too small a sum for 682N distinct natural numbers.

Credit to @sn31122 for the greedy lemmas, block argument for seven,
and rank compression in proofs/oeis-a372030.R1.H2.R1.H1.lean.
Those arguments are adapted below. The recursive estimate and the
disjoint-pair sum obstruction are new to this proof.
-/

namespace GreedyEight

open OMA.S_oeis_a372030

private lemma terms_length (k : ℕ) : (terms k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [terms, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma getD_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma terms_getD_succ {k i : ℕ} (hi : i < 2 * k + 1) :
    (terms (k + 1)).getD i 0 = (terms k).getD i 0 := by
  simp only [terms]
  exact getD_append_left (by rw [terms_length]; exact hi)

private lemma terms_getD_le {k k' i : ℕ} (hkk : k ≤ k') (hi : i < 2 * k + 1) :
    (terms k').getD i 0 = (terms k).getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, terms_getD_succ (by omega), ih (by omega)]

private lemma a_eq_terms_getD {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ 2 * k + 1) :
    a n = (terms k).getD (n - 1) 0 := by
  unfold a
  by_cases h : k ≤ n
  · exact terms_getD_le h (by omega)
  · exact (terms_getD_le (by omega) (by omega)).symm

private lemma a_one : a 1 = 1 := by
  rw [a_eq_terms_getD (k := 0) (by omega) (by omega)]
  rfl

private lemma list_mem_le_foldr_max {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private lemma choose_set_nonempty (L : List ℕ) (n : ℕ) (hy : 0 < L.getD (n - 1) 0) :
    ({m : ℕ | 0 < m ∧ m ∉ L ∧ 0 < op m (L.getD (n - 1) 0) ∧
      op m (L.getD (n - 1) 0) ∉ L ∧ op m (L.getD (n - 1) 0) ≠ m}).Nonempty := by
  refine ⟨L.foldr max 0 + 1, ?_⟩
  have h1 : 0 < L.foldr max 0 + 1 := by omega
  have h2 : L.foldr max 0 + 1 ∉ L := fun hmem => by
    have := list_mem_le_foldr_max hmem; omega
  have h3 : 0 < op (L.foldr max 0 + 1) (L.getD (n - 1) 0) := by
    unfold op; omega
  have h4 : op (L.foldr max 0 + 1) (L.getD (n - 1) 0) ∉ L := fun hmem => by
    have := list_mem_le_foldr_max hmem; unfold op at this; omega
  have h5 : op (L.foldr max 0 + 1) (L.getD (n - 1) 0) ≠ L.foldr max 0 + 1 := by
    unfold op; omega
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma choose_spec (L : List ℕ) (n : ℕ) (hy : 0 < L.getD (n - 1) 0) :
    let m := choose L n
    0 < m ∧ m ∉ L ∧ 0 < op m (L.getD (n - 1) 0) ∧
    op m (L.getD (n - 1) 0) ∉ L ∧ op m (L.getD (n - 1) 0) ≠ m :=
  Nat.sInf_mem (choose_set_nonempty L n hy)

private lemma choose_min {L : List ℕ} {n v : ℕ} (hy : 0 < L.getD (n - 1) 0)
    (hv_pos : 0 < v) (hv_not : v ∉ L) (hv_lt : v < choose L n) :
    v + L.getD (n - 1) 0 ∈ L := by
  by_contra hnot
  have hmem : v ∈ {m : ℕ | 0 < m ∧ m ∉ L ∧ 0 < op m (L.getD (n - 1) 0) ∧
      op m (L.getD (n - 1) 0) ∉ L ∧ op m (L.getD (n - 1) 0) ≠ m} := by
    refine ⟨hv_pos, hv_not, ?_, hnot, ?_⟩
    · unfold op; omega
    · unfold op; omega
  have hle : choose L n ≤ v := Nat.sInf_le hmem
  omega

private lemma getD_mem_of_lt {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private lemma terms_pos_nodup (k : ℕ) : (∀ x ∈ terms k, 0 < x) ∧ (terms k).Nodup := by
  induction k with
  | zero =>
    constructor
    · intro x hx
      simp [terms] at hx
      omega
    · simp [terms]
  | succ k ih =>
    rcases ih with ⟨hpos, hnodup⟩
    have hlen : k < (terms k).length := by rw [terms_length]; omega
    have hy : 0 < (terms k).getD k 0 := hpos _ (getD_mem_of_lt hlen)
    have hspec := choose_spec (terms k) (k + 1) (by simpa using hy)
    rcases hspec with ⟨hm_pos, hm_not, hop_pos, hop_not, hne⟩
    simp only [terms]
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with hxL | hxR
      · exact hpos x hxL
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxR
        rcases hxR with rfl | rfl
        · exact hm_pos
        · simpa using hop_pos
    · rw [List.nodup_append]
      refine ⟨hnodup, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true]
        exact ⟨fun h => hne (by simpa using h.symm), not_false⟩
      · intro x hxL y hyR heq
        subst heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hyR
        rcases hyR with rfl | rfl
        · exact hm_not hxL
        · exact hop_not hxL

private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  rw [a_eq_terms_getD hn (by omega : n ≤ 2 * n + 1)]
  have hlen : n - 1 < (terms n).length := by rw [terms_length]; omega
  exact (terms_pos_nodup n).1 _ (getD_mem_of_lt hlen)

private lemma a_injOn : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj hij
  have hi' : 1 ≤ i := hi
  have hj' : 1 ≤ j := hj
  let k := max i j
  rw [a_eq_terms_getD hi' (by omega : i ≤ 2 * k + 1),
      a_eq_terms_getD hj' (by omega : j ≤ 2 * k + 1)] at hij
  have hil : i - 1 < (terms k).length := by rw [terms_length]; omega
  have hjl : j - 1 < (terms k).length := by rw [terms_length]; omega
  rw [List.getD_eq_getElem _ _ hil, List.getD_eq_getElem _ _ hjl] at hij
  have heq : (⟨i - 1, hil⟩ : Fin (terms k).length) = ⟨j - 1, hjl⟩ :=
    (List.nodup_iff_injective_getElem.mp (terms_pos_nodup k).2) hij
  have hval : i - 1 = j - 1 := congrArg Fin.val heq
  omega

private lemma a_even_eq_choose {k : ℕ} (hk : 1 ≤ k) :
    a (2 * k) = choose (terms (k - 1)) k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [a_eq_terms_getD (k := m + 1) (by omega) (by omega)]
  simp only [terms]
  have hidx : 2 * (m + 1) - 1 = (terms m).length := by rw [terms_length]; omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

private lemma a_recurrence {k : ℕ} (hk : 1 ≤ k) :
    a (2 * k + 1) = a (2 * k) + a k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [a_even_eq_choose hk]
  rw [a_eq_terms_getD (n := 2 * (m + 1) + 1) (k := m + 1) (by omega) (by omega)]
  rw [a_eq_terms_getD (n := m + 1) (k := m) (by omega) (by omega)]
  simp only [terms]
  have hidx : 2 * (m + 1) + 1 - 1 = (terms m).length + 1 := by rw [terms_length]; omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [op]

private lemma mem_terms_iff {k x : ℕ} :
    x ∈ terms k ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 * k + 1 ∧ a j = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hlen : i < 2 * k + 1 := by rw [← terms_length k]; exact hi
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [a_eq_terms_getD (n := i + 1) (k := k) (by omega) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rintro ⟨j, hj1, hj2, rfl⟩
    rw [a_eq_terms_getD hj1 hj2]
    exact getD_mem_of_lt (by rw [terms_length]; omega)

private lemma eventually_large (B : ℕ) : ∃ K ≥ 1, ∀ n ≥ K, B ≤ a n := by
  have hfin : ({n : ℕ | 1 ≤ n ∧ a n < B}).Finite := by
    apply Set.Finite.of_finite_image (f := a)
    · exact (Set.finite_Iio B).subset (by rintro _ ⟨n, hn, rfl⟩; exact hn.2)
    · exact fun i hi j hj => a_injOn hi.1 hj.1
  obtain ⟨K, hK⟩ := hfin.bddAbove
  refine ⟨K + 1, by omega, fun n hn => ?_⟩
  by_contra! h
  have := hK (show n ∈ {n : ℕ | 1 ≤ n ∧ a n < B} from ⟨by omega, h⟩)
  omega

private lemma greedy_alternative {k v : ℕ} (hk : 1 ≤ k) (hv : 1 ≤ v) (hlt : v < a (2*k)) :
    ∃ j, 1 ≤ j ∧ j < 2*k ∧ (a j = v ∨ a j = v + a k) := by
  obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k-1, by omega⟩
  by_cases hmem : v ∈ terms u
  · obtain ⟨j,hj,hle,he⟩ := mem_terms_iff.mp hmem
    exact ⟨j,hj,by omega,Or.inl he⟩
  have hy := a_eq_terms_getD (n := u+1) (k := u) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hy
  rw [a_even_eq_choose hk, Nat.add_sub_cancel] at hlt
  have hx := choose_min (L := terms u) (n := u+1)
    (by rw [Nat.add_sub_cancel, ← hy]; exact a_pos hk) hv hmem hlt
  simp only [Nat.add_sub_cancel, ← hy] at hx
  obtain ⟨j,hj,hle,he⟩ := mem_terms_iff.mp hx
  exact ⟨j,hj,by omega,Or.inr he⟩

private lemma blocked_before {k v : ℕ} (hk : 1 ≤ k) (hv : 1 ≤ v) (hlt : v < a (2*k))
    (hmiss : ∀ n, 1 ≤ n → a n ≠ v) :
    ∃ j, 1 ≤ j ∧ j < 2*k ∧ a j = v + a k := by
  obtain ⟨j,hj,hl,he⟩ := greedy_alternative hk hv hlt
  exact ⟨j,hj,hl,he.resolve_left (hmiss j hj)⟩

/-- Above the last represented multiple, each new sum lies less than one
modulus above an earlier value, in the residue class of its parent. -/
private lemma earlier_in_parent_class {p T : ℕ} (hp : 0 < p)
    (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ p ∣ a n) :
    ∃ K ≥ 1, ∀ k ≥ K, ∃ j, 1 ≤ j ∧ j < 2*k ∧ T ≤ a j ∧
      ¬ p ∣ a j ∧ a (2*k+1) = a j + a (2*k) % p := by
  obtain ⟨K,hK,hlarge⟩ := eventually_large (T + p)
  refine ⟨K,hK,fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  let b := a (2*k)
  have hb : T + p ≤ b := hlarge _ (by omega)
  have hrem : 0 < b % p := Nat.pos_of_ne_zero fun h =>
    hmiss _ (by omega) (by dsimp [b] at *; omega) (Nat.dvd_of_mod_eq_zero h)
  have hrem_lt := Nat.mod_lt b hp
  have hdiv := Nat.mod_add_div b p
  let m := p * (b / p)
  have hmT : T ≤ m := by dsimp [m]; omega
  have hmpos : 1 ≤ m := by dsimp [m]; omega
  have hmb : m < b := by dsimp [m]; omega
  have hm : ∀ n, 1 ≤ n → a n ≠ m := by
    intro n hn he
    apply hmiss n hn (he ▸ hmT)
    exact he ▸ dvd_mul_right p _
  obtain ⟨j,hj,hlt,he⟩ := blocked_before hk1 hmpos hmb hm
  have hTj : T ≤ a j := by omega
  refine ⟨j,hj,hlt,hTj,hmiss j hj hTj,?_⟩
  rw [a_recurrence hk1]
  change b + a k = a j + b % p
  dsimp [m] at he
  omega

/-- If large multiples of p are omitted, a block of L late pairs can raise
the previous maximum by at most p*(h+2) whenever 2*h exceeds L.
Two different residue classes below a putative higher record would each
require h distinct new odd terms in this block. -/
private theorem two_class_block_bound {p T K k B L h : ℕ} (hp : 0 < p) (hcount : L < 2*h)
    (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ p ∣ a n)
    (hlarge : ∀ i ≥ K, T+p*(L+2)+1 ≤ a i)
    (hprev : ∀ i ≥ K, ∃ j, 1 ≤ j ∧ j < 2*i ∧ T ≤ a j ∧ ¬ p ∣ a j ∧
      a (2*i+1) = a j + a (2*i) % p)
    (hK : 1 ≤ K) (hk : K ≤ k)
    (hB : ∀ i, 1 ≤ i → i ≤ 2*k+1 → a i ≤ B) :
    ∀ i, 1 ≤ i → i ≤ 2*(k+L)+1 → a i ≤ B+p*(h+2) := by
  have coarse (s : ℕ) : ∀ i, 1 ≤ i → i ≤ 2*(k+s)+1 → a i ≤ B+p*s := by
    induction s with
    | zero => simpa using hB
    | succ s ih =>
      intro i hi hbound
      rw [Nat.mul_succ]
      by_cases h : i ≤ 2*(k+s)+1
      · have := ih i hi h
        omega
      · let l := k+s+1
        have hcases : i = 2*l ∨ i = 2*l+1 := by dsimp [l]; omega
        obtain ⟨j,hj,hl,_,_,he⟩ := hprev l (by dsimp [l]; omega)
        have hjB := ih j hj (by dsimp [l] at hl; omega)
        have hr := a_recurrence (k := l) (by dsimp [l]; omega)
        have hrem := Nat.mod_lt (a (2*l)) hp
        rcases hcases with rfl | rfl <;> omega
  have hsize : p*(L+2) = p*L+2*p := by ring
  let S := (Finset.Ioc k (k+L)).image (fun l => a (2*l+1))
  have scard : S.card ≤ L := Finset.card_image_le.trans (by simp)
  have odd (i : ℕ) (hi : 1 ≤ i) (hn : i ≤ 2*(k+L)+1) (hx : B < a i) :
      ∃ l, k < l ∧ l ≤ k+L ∧ i = 2*l+1 := by
    have hl : 2*k+1 < i := by
      by_contra! he
      exact (Nat.not_lt_of_ge (hB i hi he)) hx
    let l := i/2
    have hw : k < l ∧ l ≤ k+L := by dsimp [l]; omega
    have hc := coarse L (2*l+1) (by omega) (by omega)
    have hd := hlarge l (by omega)
    have hr := a_recurrence (k := l) (by omega)
    refine ⟨l, hw.1, hw.2, ?_⟩
    have hcases : i = 2*l ∨ i = 2*l+1 := by dsimp [l]; omega
    rcases hcases with h | h
    · rw [h] at hx
      omega
    · exact h
  have stripe {l y : ℕ} (hl : k < l) (hle : l ≤ k+L)
      (hy : B < y) (hyr : y < a (2*l+1)) (hmod : y % p = a l % p) : y ∈ S := by
    have hbig := hlarge (2*l) (by omega)
    have hc := coarse L (2*l+1) (by omega) (by omega)
    have hr := a_recurrence (k := l) (by omega)
    have hd : p ∣ y-a l := (Nat.modEq_iff_dvd' (by omega : a l ≤ y)).mp hmod.symm
    have hmy : ∀ n, 1 ≤ n → a n ≠ y-a l := by
      intro n hn he
      exact hmiss n hn (by omega) (he ▸ hd)
    obtain ⟨j,hj,hjl,he⟩ := blocked_before (k := l) (v := y-a l)
      (by omega) (by omega) (by omega) hmy
    have hjy : a j = y := by omega
    obtain ⟨u,hu,hu',heu⟩ := odd j hj (by omega) (by omega)
    exact Finset.mem_image.mpr ⟨u,Finset.mem_Ioc.mpr ⟨hu,hu'⟩,heu ▸ hjy⟩
  intro i hi hn
  by_contra! hbig
  obtain ⟨l,hl,hle,rfl⟩ := odd i hi hn (by omega)
  obtain ⟨j,hj,hjl,_,_,he⟩ := hprev l (by omega)
  have hr := a_recurrence (k := l) (by omega)
  have hrem := Nat.mod_lt (a (2*l)) hp
  have hwidth : p*(h+2) = p*h+2*p := by ring
  obtain ⟨u,hu,hue,hju⟩ := odd j hj (by omega) (by omega)
  have hur := a_recurrence (k := u) (by omega)
  have hdu := hmiss (2*u) (by omega) (by have := hlarge (2*u) (by omega); omega)
  rw [hju] at he
  have hjmod : a (2*u+1) % p = a l % p := by
    have ha := Nat.mod_add_div (a (2*l)) p
    have hx : a (2*u+1) = a l + p*(a (2*l)/p) := by omega
    simp [hx]
  have hne : a l % p ≠ a u % p := by
    intro heq
    have hEq : a u ≡ a (2*u+1) [MOD p] := (hjmod.trans heq).symm
    have hh := (Nat.modEq_iff_dvd' (by omega : a u ≤ a (2*u+1))).mp hEq
    rw [hur,Nat.add_sub_cancel] at hh
    exact hdu hh
  let base := p*(B/p+1)
  have hbase : B < base ∧ base ≤ B+p := by
    have := Nat.mod_add_div B p
    have := Nat.mod_lt B hp
    dsimp [base]; rw [Nat.mul_succ]; omega
  let label (x : ℕ × ℕ) := base+p*x.1+x.2
  let offsets : Finset ℕ := {a l % p, a u % p}
  let cells := (Finset.range h) ×ˢ offsets
  have residue (x : ℕ × ℕ) (hx : x.2 < p) : label x % p = x.2 := by
    simp [label,base,Nat.add_mod,Nat.mod_eq_of_lt hx]
  have offsets_lt {r : ℕ} (hr : r ∈ offsets) : r < p := by
    rcases Finset.mem_insert.mp hr with heq | hm
    · exact heq ▸ Nat.mod_lt _ hp
    · exact (Finset.mem_singleton.mp hm) ▸ Nat.mod_lt _ hp
  have maps : Set.MapsTo label (↑cells) (↑S) := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := Finset.mem_product.mp hx
    have hxp := offsets_lt hx2
    have hm := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (Finset.mem_range.mp hx1))
    rw [Nat.mul_succ] at hm
    have hy : B < label x ∧ label x ≤ B+p+p*h := by dsimp [label]; omega
    have hres := residue x hxp
    rcases Finset.mem_insert.mp hx2 with hq | hq
    · exact stripe hl hle hy.1 (by omega) (hres.trans hq)
    · exact stripe hu hue hy.1 (by omega) (hres.trans (Finset.mem_singleton.mp hq))
  have hinj : Set.InjOn label (↑cells) := by
    intro x hx y hy heq
    have hx' := residue x (offsets_lt (Finset.mem_product.mp hx).2)
    have hy' := residue y (offsets_lt (Finset.mem_product.mp hy).2)
    have hs : x.2 = y.2 := hx'.symm.trans ((congrArg (· % p) heq).trans hy')
    have hm : p*x.1 = p*y.1 := by dsimp [label] at heq; omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp hm) hs
  have hbound := Finset.card_le_card_of_injOn label maps hinj
  have hoff : offsets.card = 2 := by simp [offsets,hne]
  rw [show cells.card = h*2 by simp [cells,hoff]] at hbound
  omega

/-- Uniform growth bound over late blocks under the missing-multiple hypothesis. -/
private theorem omitted_multiples_block_growth {p T : ℕ} (hp : 0 < p)
    (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ p ∣ a n) (L h : ℕ) (hcount : L < 2*h) :
    ∃ K ≥ 1, ∀ k ≥ K, ∀ B, (∀ i, 1 ≤ i → i ≤ 2*k+1 → a i ≤ B) →
      ∀ i, 1 ≤ i → i ≤ 2*(k+L)+1 → a i ≤ B+p*(h+2) := by
  obtain ⟨J,hJ,hprev⟩ := earlier_in_parent_class hp hmiss
  obtain ⟨D,_,hlarge⟩ := eventually_large (T+p*(L+2)+1)
  let K := max D J
  have hK : 1 ≤ K := hJ.trans (le_max_right ..)
  refine ⟨K,hK,fun k hk B hB => ?_⟩
  exact two_class_block_bound hp hcount hmiss (fun i hi => hlarge i ((le_max_left ..).trans hi))
    (fun i hi => hprev i ((le_max_right ..).trans hi)) hK hk hB

private def eightStripe (base r n : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun i => base+8*i+r)

private lemma eightStripe_card (base r n : ℕ) : (eightStripe base r n).card = n := by
  rw [eightStripe,Finset.card_image_of_injective]
  · simp
  · intro i j h
    dsimp at h
    omega

private lemma eightStripe_disjoint {base r s m n : ℕ} (hr : r < 8) (hs : s < 8)
    (hne : r ≠ s) : Disjoint (eightStripe base r m) (eightStripe base s n) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hy
  omega

private lemma eightStripe_count {base r s m n : ℕ} {S : Finset ℕ}
    (hr : r < 8) (hs : s < 8) (hrs : r ≠ s)
    (hx : eightStripe base r m ⊆ S) (hy : eightStripe base s n ⊆ S) :
    m+n ≤ S.card := by
  have hc := Finset.card_le_card (Finset.union_subset hx hy)
  rwa [Finset.card_union_of_disjoint (eightStripe_disjoint hr hs hrs),
    eightStripe_card,eightStripe_card] at hc

private lemma eightStripe_count_three {base r s u m n q : ℕ} {S : Finset ℕ}
    (hr : r < 8) (hs : s < 8) (hu : u < 8) (hrs : r ≠ s) (hru : r ≠ u) (hsu : s ≠ u)
    (hx : eightStripe base r m ⊆ S) (hy : eightStripe base s n ⊆ S)
    (hz : eightStripe base u q ⊆ S) : m+n+q ≤ S.card := by
  have hd : Disjoint (eightStripe base r m ∪ eightStripe base s n) (eightStripe base u q) :=
    disjoint_sup_left.mpr ⟨eightStripe_disjoint hr hu hru,eightStripe_disjoint hs hu hsu⟩
  have hc := Finset.card_le_card (Finset.union_subset (Finset.union_subset hx hy) hz)
  rwa [Finset.card_union_of_disjoint hd,
    Finset.card_union_of_disjoint (eightStripe_disjoint hr hs hrs),
    eightStripe_card,eightStripe_card,eightStripe_card] at hc

/-- Four aligned parents cannot alternate between two residues if the common
ancestor has nonzero residue. -/
private lemma eight_four {t : ℕ} (ht : 1 ≤ t) (hn : ¬8 ∣ a t)
    (h₀ : a (4*t) % 8 = a (4*t+2) % 8)
    (h₁ : a (4*t+1) % 8 = a (4*t+3) % 8) : False := by
  have h := a_recurrence ht
  have h₀' := a_recurrence (k := 2*t) (by omega)
  have h₁' := a_recurrence (k := 2*t+1) (by omega)
  rw [show 2*(2*t)=4*t by omega] at h₀'
  rw [show 2*(2*t+1)=4*t+2 by omega] at h₁'
  rw [show 4*t+2+1=4*t+3 by omega] at h₁'
  change a (4*t+1) ≡ a (4*t+3) [MOD 8] at h₁
  rw [h₀',h₁'] at h₁
  have he := Nat.ModEq.add_left_cancel (show a (4*t) ≡ a (4*t+2) [MOD 8] from h₀) h₁
  exact hn ((Nat.modEq_iff_dvd' (by omega : a (2*t) ≤ a (2*t+1))).mp he |>
    fun hh => by rwa [h,Nat.add_sub_cancel_left] at hh)

/-- A short block begins above a prefix maximum B. All higher values are odd
children, and a high child needs every lower value of the parent residue
above B to have occurred as an earlier odd child of this block. -/
private lemma eight_block_setup {T : ℕ}
    (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ 8 ∣ a n) :
    ∃ K ≥ 1, ∀ k ≥ K, ∀ B, (∀ i, 1 ≤ i → i ≤ 2*k+1 → a i ≤ B) →
      (∀ i, 1 ≤ i → i ≤ 2*(k+100000)+1 → B < a i →
        ∃ l, k < l ∧ l ≤ k+100000 ∧ i = 2*l+1) ∧
      (∀ l, k < l → l ≤ k+100000 → ∀ y, B < y → y < a (2*l+1) →
        y%8 = a l%8 → ∃ j, k < j ∧ j < l ∧ a (2*j+1) = y) ∧
      (∀ l, k < l → l ≤ k+100000 → a (2*l+1)%8 ≠ a l%8) ∧
      (∀ t, k < 4*t → ¬8 ∣ a t) := by
  obtain ⟨J,hJ,hbound⟩ := omitted_multiples_block_growth (p := 8) (by decide)
    hmiss 100000 50001 (by decide)
  obtain ⟨D,hD,hlarge⟩ := eventually_large (T+500000)
  refine ⟨J+4*D,by omega,?_⟩
  intro k hk B hB
  have coarse := hbound k (by omega) B hB
  have odd (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ 2*(k+100000)+1) (hx : B < a i) :
      ∃ l, k < l ∧ l ≤ k+100000 ∧ i = 2*l+1 := by
    have hl : 2*k+1 < i := by
      by_contra! h
      exact (Nat.not_lt_of_ge (hB i hi h)) hx
    let l := i/2
    have hcut : k < l ∧ l ≤ k+100000 := by dsimp [l]; omega
    refine ⟨l,hcut.1,hcut.2,?_⟩
    have hc := coarse (2*l+1) (by omega) (by omega)
    have hd := hlarge l (by omega)
    have hr := a_recurrence (k := l) (by omega)
    have he : i=2*l ∨ i=2*l+1 := by dsimp [l]; omega
    rcases he with he | he
    · rw [he] at hx
      omega
    · exact he
  refine ⟨odd,?_,?_,?_⟩
  · intro l hl hle y hy hyr hres
    have hc := coarse (2*l+1) (by omega) (by omega)
    have hb := hlarge (2*l) (by omega)
    have hr := a_recurrence (k := l) (by omega)
    have hm : ∀ n, 1 ≤ n → a n ≠ y-a l := by
      intro n hn he
      apply hmiss n hn (by omega)
      omega
    obtain ⟨i,hi,hil,he⟩ := blocked_before (k := l) (v := y-a l)
      (by omega) (by omega) (by omega) hm
    obtain ⟨j,hj,_,hij⟩ := odd i hi (by omega) (by omega)
    rw [hij] at he
    exact ⟨j,hj,by omega,by omega⟩
  · intro l hl _
    have hr := a_recurrence (k := l) (by omega)
    have hb := hmiss (2*l) (by omega) (by have := hlarge (2*l) (by omega); omega)
    omega
  · intro t ht
    apply hmiss t (by omega)
    have := hlarge t (by omega)
    omega

private noncomputable def eightOdds (k l : ℕ) : Finset ℕ :=
  (Finset.Ioc k l).image (fun j => a (2*j+1))

private lemma eightOdds_card (k l : ℕ) : (eightOdds k l).card ≤ l-k :=
  Finset.card_image_le.trans (by simp)

private lemma eight_stripe_before {k B base l n : ℕ} (hbase : B < base)
    (hmod : base%8=0) (hhigh : base+8*n ≤ a (2*l+1))
    (hstripe : ∀ y, B < y → y < a (2*l+1) → y%8 = a l%8 →
      ∃ j, k < j ∧ j < l ∧ a (2*j+1) = y) :
    eightStripe base (a l%8) n ⊆ eightOdds k l := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  have hil := Finset.mem_range.mp hi
  obtain ⟨j,hj,hjl,he⟩ := hstripe (base+8*i+a l%8) (by omega) (by omega) (by omega)
  exact Finset.mem_image.mpr ⟨j,Finset.mem_Ioc.mpr ⟨hj,hjl.le⟩,he⟩

private lemma eightOdds_mono {k l m : ℕ} (hl : l ≤ m) : eightOdds k l ⊆ eightOdds k m := by
  apply Finset.image_subset_image
  exact Finset.Ioc_subset_Ioc le_rfl hl

/- Reapply the same estimate to the earlier prefix below the last
possible competing class. This lets us keep the cost of the forced
alternation at every height. -/
set_option maxHeartbeats 3000000 in
private lemma layered_bound {k B base r s : ℕ}
    (hbase : B < base) (hmod : base%8=0) (hrs : r<s) (hs : s<8)
    (hstripe : ∀ l, k < l → l ≤ k+100000 → ∀ y, B < y → y < a (2*l+1) →
      y%8 = a l%8 → ∃ j, k < j ∧ j < l ∧ a (2*j+1) = y)
    (hdiff : ∀ l, k < l → l ≤ k+100000 → a (2*l+1)%8 ≠ a l%8)
    (hnz : ∀ t, k < 4*t → ¬8 ∣ a t)
    (H q : ℕ) (hq : q ≤ k+100000)
    (hR : eightStripe base r H ⊆ eightOdds k q)
    (hS : eightStripe base s H ⊆ eightOdds k q) :
    53*H ≤ 20*(q-k)+12000 := by
  classical
  induction H using Nat.strong_induction_on generalizing q with
  | h H ih =>
  by_contra! hbad
  have two := (eightStripe_count (r := r) (s := s) (by omega) hs hrs.ne hR hS).trans
    (eightOdds_card _ _)
  let z := q-k-2*H+1
  let count := 2*(H-z)
  have hz : z < H := by dsimp [z]; omega
  have hcnt : 4 ≤ count := by dsimp [count,z]; omega
  have top (l : ℕ) (hl : k<l) (hle : l≤q) (hy : base+8*z ≤ a (2*l+1)) :
      a l%8 = r ∨ a l%8 = s := by
    by_contra! h
    have hz := eight_stripe_before hbase hmod hy (hstripe l hl (hle.trans hq))
    have hc := eightStripe_count_three (by omega) hs (Nat.mod_lt (a l) (by decide)) hrs.ne
      (Ne.symm h.1) (Ne.symm h.2) hR hS (hz.trans (eightOdds_mono hle))
    have := eightOdds_card k (q)
    dsimp [z] at *
    omega
  -- Above that layer the two required classes must be produced in
  -- increasing order, each by a parent in the opposite class.
  let y (i : ℕ) := base + 8*(z+i/2) + (if i%2=0 then r else s)
  have ym (i : ℕ) (hi : i<count) : y i ∈ eightOdds k (q) := by
    dsimp [y]
    split
    · exact hR (Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (by omega),rfl⟩)
    · exact hS (Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (by omega),rfl⟩)
  let f (i : ℕ) := if h : y i ∈ eightOdds k (q) then Nat.find (Finset.mem_image.mp h) else 0
  have spec (i : ℕ) (hi : i<count) : k < f i ∧ f i ≤ q ∧ a (2*f i+1) = y i := by
    dsimp [f]
    rw [dif_pos (ym i hi)]
    obtain ⟨hm,he⟩ := Nat.find_spec (Finset.mem_image.mp (ym i hi))
    exact ⟨(Finset.mem_Ioc.mp hm).1,(Finset.mem_Ioc.mp hm).2,he⟩
  have res (i : ℕ) (hi : i<count) : a (f i)%8 = if i%2=0 then s else r := by
    obtain ⟨hl,hle,he⟩ := spec i hi
    have htop := top (f i) hl hle (by rw [he]; dsimp [y]; omega)
    have hne := hdiff (f i) hl (hle.trans hq)
    rw [he] at hne
    dsimp [y] at hne
    split <;> rename_i hh
    · simp only [if_pos hh] at hne
      omega
    · simp only [if_neg hh] at hne
      omega
  have inc (i : ℕ) (hi : i+1<count) : f i < f (i+1) := by
    obtain ⟨hl,hle,he⟩ := spec (i+1) hi
    have hprev := spec i (by omega)
    have hres := res (i+1) hi
    have hy : y i < y (i+1) := by dsimp [y]; split <;> split <;> omega
    obtain ⟨j,hj,hjl,hval⟩ := hstripe (f (i+1)) hl (hle.trans hq) (y i) (by dsimp [y]; omega)
      (he ▸ hy) (by rw [hres]; dsimp [y]; split <;> split <;> omega)
    have hh := a_injOn (x₁ := 2*j+1) (x₂ := 2*f i+1) (by change 1 ≤ _; omega)
      (by change 1 ≤ _; omega) (hval.trans hprev.2.2.symm)
    omega
  -- Before the third of these values, both lower portions are present.
  have low : 53*z ≤ 20*(f 2-k)+12000 := by
    have h₀ := spec 0 (by omega)
    have h₁ := spec 1 (by omega)
    have z₀ := eight_stripe_before (n := z) hbase hmod
      (by rw [h₀.2.2]; dsimp [y]; omega) (hstripe (f 0) h₀.1 (h₀.2.1.trans hq))
    have z₁ := eight_stripe_before (n := z) hbase hmod
      (by rw [h₁.2.2]; dsimp [y]; omega) (hstripe (f 1) h₁.1 (h₁.2.1.trans hq))
    rw [res 0 (by omega)] at z₀
    rw [res 1 (by omega)] at z₁
    simp only [Nat.zero_mod,ite_true] at z₀
    have h01 : f 0 < f 1 := inc 0 (by omega)
    have h12 : f 1 < f 2 := inc 1 (by omega)
    have hsub₀ := z₀.trans (eightOdds_mono (show f 0 ≤ f 2 by omega))
    have hsub₁ := z₁.trans (eightOdds_mono (show f 1 ≤ f 2 by omega))
    exact ih z hz (f 2) ((spec 2 (by omega)).2.1.trans hq) hsub₁ hsub₀
  -- Four successive selected parents must cross an aligned group of four.
  have jump (i : ℕ) (hi : i+3<count) : f i/4 < f (i+3)/4 := by
    have h₀ := inc i (by omega)
    have h₁ : f (i+1) < f (i+2) := inc (i+1) (by omega)
    have h₂ : f (i+2) < f (i+3) := inc (i+2) hi
    by_contra! h
    let t := f i/4
    have ft : f i=4*t := by dsimp [t]; omega
    have ft₁ : f (i+1)=4*t+1 := by dsimp [t] at *; omega
    have ft₂ : f (i+2)=4*t+2 := by dsimp [t] at *; omega
    have ft₃ : f (i+3)=4*t+3 := by dsimp [t] at *; omega
    have hki := (spec i (by omega)).1
    apply eight_four (t := t) (by omega) (hnz t (by omega))
    · rw [← ft₂,← ft,res i (by omega),res (i+2) (by omega)]
      split <;> split <;> first | rfl | omega
    · rw [← ft₁,← ft₃,res (i+1) (by omega),res (i+3) hi]
      split <;> split <;> first | rfl | omega
  have steps (j : ℕ) (hj : 2+3*j<count) : f 2/4+j ≤ f (2+3*j)/4 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := ih (by omega)
      have hh := jump (2+3*j) (by omega)
      rw [show 2+3*(j+1)=(2+3*j)+3 by omega]
      omega
  let j := (count-3)/3
  have hj : 2+3*j < count := by dsimp [j]; omega
  have hc := steps j hj
  have hu := (spec (2+3*j) hj).2.1
  have hl := (spec 2 (by omega)).1
  dsimp [j,count,z] at *
  omega

private lemma eight_block_growth {T : ℕ}
    (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ 8 ∣ a n) :
    ∃ K ≥ 1, ∀ k ≥ K, ∀ B, (∀ i, 1 ≤ i → i ≤ 2*k+1 → a i ≤ B) →
      ∀ i, 1 ≤ i → i ≤ 2*(k+100000)+1 → a i ≤ B+303872 := by
  obtain ⟨D,hD,hsetup⟩ := eight_block_setup hmiss
  obtain ⟨J,hJ,hprev⟩ := earlier_in_parent_class (p := 8) (by decide) hmiss
  refine ⟨D+J,by omega,?_⟩
  intro k hk B hB i hi hle
  obtain ⟨odd,stripe,diff,nz⟩ := hsetup k (by omega) B hB
  by_contra! hbig
  obtain ⟨l,hl,hlu,rfl⟩ := odd i hi hle (by omega)
  obtain ⟨j,hj,hjl,_,_,he⟩ := hprev l (by omega)
  obtain ⟨u,hu,huu,hju⟩ := odd j hj (by omega) (by omega)
  rw [hju] at he
  have hr := a_recurrence (k := l) (by omega)
  have heq : a (2*u+1) % 8 = a l % 8 := by omega
  have hne := diff u hu huu
  rw [heq] at hne
  let base := 8*(B/8+1)
  have hbase : B < base := by dsimp [base]; omega
  have hm : base % 8=0 := by dsimp [base]; omega
  have one (w : ℕ) (hw : k<w) (hwu : w≤k+100000) (hwv : base+8*37980 ≤ a (2*w+1)) :
      eightStripe base (a w%8) 37980 ⊆ eightOdds k (k+100000) :=
    (eight_stripe_before hbase hm hwv (stripe w hw hwu)).trans (eightOdds_mono hwu)
  have h₁ := one l hl hlu (by dsimp [base]; omega)
  have h₂ := one u hu huu (by dsimp [base]; omega)
  rcases lt_or_gt_of_ne hne with hh | hh
  · have h := layered_bound hbase hm hh (Nat.mod_lt _ (by decide)) stripe diff nz 37980 (k+100000) le_rfl h₁ h₂
    omega
  · have h := layered_bound hbase hm hh (Nat.mod_lt _ (by decide)) stripe diff nz 37980 (k+100000) le_rfl h₂ h₁
    omega

set_option maxRecDepth 8192 in
private lemma eight_envelope {T : ℕ} (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ 8 ∣ a n) :
    ∃ C, ∀ n, 100*(a n - a n/8) ≤ 133*n+C := by
  obtain ⟨K,_,hblock⟩ := eight_block_growth hmiss
  let B := (terms K).foldr max 0
  have bound (s : ℕ) : ∀ i, 1 ≤ i → i ≤ 2*(K+100000*s)+1 → a i ≤ B+303872*s := by
    induction s with
    | zero =>
      intro i hi hle
      simpa using list_mem_le_foldr_max (mem_terms_iff.mpr ⟨i,hi,by omega,rfl⟩ :
        a i ∈ terms K)
    | succ s ih =>
      intro i hi hle
      rw [Nat.mul_succ,← Nat.add_assoc] at hle ⊢
      exact hblock (K+100000*s) (Nat.le_add_right ..) _ ih i hi hle
  refine ⟨100*B+31000000,fun n => ?_⟩
  by_cases hn : n=0
  · subst n
    have ha : a 0=1 := by rfl
    omega
  have hh := bound (n/200000+1) n (by omega) (by omega)
  omega

open Finset

/-- Pair a set of indices with their doubles. The iteration sends a
set S to all odd indices in the new interval together with 4S. -/
private lemma extend_matching (m c : ℕ)
    (h : ∃ S : Finset ℕ, S.card = c ∧ (∑ i ∈ S, i) = c*m ∧
      ∀ i ∈ S, 2*i ∉ S) :
    ∃ S : Finset ℕ, S.card = 4*m+c ∧ (∑ i ∈ S, i) = (4*m+c)*(4*m) ∧
      ∀ i ∈ S, 2*i ∉ S := by
  obtain ⟨S,hc,hs,hpair⟩ := h
  let A (t : ℕ) := (range t).image fun i => 2*i+1
  let B := S.image fun i => 4*i
  have ha (t) (x) : x ∈ A t ↔ ∃ i < t, 2*i+1=x := by simp [A]
  have hb (x) : x ∈ B ↔ ∃ i ∈ S, 4*i=x := by simp [B]
  have hd : Disjoint (A (4*m)) B := by
    refine disjoint_left.mpr ?_
    intro x h₁ h₂
    obtain ⟨i,_,hi⟩ := (ha _ _).mp h₁
    obtain ⟨j,_,hj⟩ := (hb _).mp h₂
    omega
  have inj : Function.Injective (fun i : ℕ => 2*i+1) := by
    intro i j h
    dsimp at h
    omega
  have inj' : Function.Injective (fun i : ℕ => 4*i) := by
    intro i j h
    dsimp at h
    omega
  refine ⟨A (4*m) ∪ B,?_,?_,?_⟩
  · rw [card_union_of_disjoint hd]
    simp [A,B,card_image_of_injective _ inj,card_image_of_injective _ inj',hc]
  · have odd_sum (t) : (∑ i ∈ A t, i) = t*t := by
      unfold A
      rw [sum_image inj.injOn]
      induction t with
      | zero => simp
      | succ t ih => rw [sum_range_succ,ih]; ring
    rw [sum_union hd,odd_sum]
    unfold B
    rw [sum_image inj'.injOn,← Finset.mul_sum,hs]
    ring
  · intro i hi h2
    rw [mem_union,ha,hb] at hi h2
    rcases h2 with ⟨j,_,hj⟩ | ⟨j,hj,hji⟩
    · omega
    rcases hi with ⟨l,_,hl⟩ | ⟨l,hl,hli⟩
    · omega
    have eq : j = 2*l := by omega
    exact hpair l hl (eq ▸ hj)

private lemma matching (N : ℕ) :
    ∃ S : Finset ℕ, S.card = 341*N ∧ (∑ i ∈ S, i) = 341*N*(256*N) ∧
      ∀ i ∈ S, 2*i ∉ S := by
  have h : ∃ S : Finset ℕ, S.card = N ∧ (∑ i ∈ S, i) = N*N ∧
      ∀ i ∈ S, 2*i ∉ S := by
    let A (t : ℕ) := (range t).image fun i => 2*i+1
    have inj : Function.Injective (fun i : ℕ => 2*i+1) := by
      intro i j h; dsimp at h; omega
    refine ⟨A N,by simp [A,card_image_of_injective _ inj],?_,?_⟩
    · unfold A
      rw [sum_image inj.injOn]
      induction N with
      | zero => simp
      | succ n ih => rw [sum_range_succ,ih]; ring
    · intro i _ h₂
      obtain ⟨j,_,hj⟩ := mem_image.mp h₂
      omega
  have h1 := extend_matching _ _ h
  have h2 := extend_matching _ _ h1
  have h3 := extend_matching _ _ h2
  have h4 := extend_matching _ _ h3
  obtain ⟨S,hc,hs,hp⟩ := h4
  exact ⟨S,hc.trans (by ring),hs.trans (by ring),hp⟩

private lemma min_sum_nat (s : Finset ℕ) :
    s.card*s.card ≤ 2*(∑ i ∈ s, i)+s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert x s hx ih =>
    have hn : x ∉ s := fun h => (Nat.lt_irrefl x) (hx x h)
    have hc : s.card ≤ x := by
      have hs : s ⊆ Finset.range x := fun y hy => Finset.mem_range.mpr (hx y hy)
      simpa using Finset.card_le_card hs
    rw [card_insert_of_notMem hn, sum_insert hn]
    nlinarith

private theorem envelope_obstruction {g : ℕ → ℕ} (hg : Function.Injective g) (D : ℕ)
    (hu : ∀ n, 100*g n ≤ 133*n+D)
    (hr : ∀ k, g (2*k)+g k ≤ g (2*k+1)+D) : False := by
  let N := D+10
  obtain ⟨S,hc,hs,hpair⟩ := matching N
  let T := S.image fun i => 2*i
  have inj : Function.Injective (fun i : ℕ => 2*i) := by
    intro i j h; dsimp at h; omega
  have hd : Disjoint T S := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hpair i hi hy
  have ht := min_sum_nat ((T ∪ S).image g)
  rw [card_image_of_injective _ hg,card_union_of_disjoint hd,sum_image hg.injOn,
    sum_union hd] at ht
  unfold T at ht
  rw [card_image_of_injective _ inj,sum_image inj.injOn,hc,← sum_add_distrib] at ht
  have hb : (∑ k ∈ S, 100*(g (2*k)+g k)) ≤ ∑ k ∈ S, (266*k+(133+101*D)) := by
    apply sum_le_sum
    intro k _
    have := hu (2*k+1)
    have := hr k
    omega
  rw [← Finset.mul_sum,sum_add_distrib (f := fun k => 266*k),← Finset.mul_sum,hs,sum_const,hc,smul_eq_mul] at hb
  dsimp [N] at ht hb
  nlinarith only [ht,hb,Nat.zero_le D]

private lemma compressed_envelope_impossible {T : ℕ}
    (hmiss : ∀ n, 1 ≤ n → T ≤ a n → ¬ 8 ∣ a n)
    (henv : ∃ C, ∀ n, 100*(a n - a n/8) ≤ 133*n+C) : False := by
  obtain ⟨C,hC⟩ := henv
  obtain ⟨N,hN,hT⟩ := eventually_large T
  -- Compress the nonmultiples to consecutive ranks and reserve the first N ranks
  -- for the finite initial segment, where multiples may still occur.
  let f (n : ℕ) := a n - a n / 8
  let g (n : ℕ) := if n < N then n else N+f n
  have hg : Function.Injective g := by
    intro i j he
    dsimp [g] at he
    split at he <;> split at he
    · exact he
    · omega
    · omega
    · have hi := hmiss i (by omega) (hT _ (by omega))
      have hj := hmiss j (by omega) (hT _ (by omega))
      apply a_injOn (by change 1 ≤ i; omega) (by change 1 ≤ j; omega)
      dsimp [f] at he; omega
  have gu (n : ℕ) : g n ≤ f n+N := by dsimp [g]; split <;> omega
  have fu (n : ℕ) : f n ≤ g n+2*N+C := by
    have hc : 100*f n ≤ 133*n+C := hC n
    dsimp [g]; split <;> omega
  have step (k : ℕ) : f (2*k) + f k ≤ f (2*k+1) + 2 := by
    by_cases h : k = 0
    · subst k
      have h0 : a 0 = 1 := by rfl
      simp only [Nat.mul_zero,Nat.zero_add,f,h0,a_one]
      decide
    · have := a_recurrence (k := k) (by omega)
      dsimp [f]; omega
  apply envelope_obstruction hg (100*N+C+150)
  · intro n
    have := gu n
    have := hC n
    change 100*f n ≤ 133*n+C at this
    omega
  · intro k
    have := gu (2*k)
    have := gu k
    have := fu (2*k+1)
    have := step k
    omega

theorem arbitrarily_large_eights (T : ℕ) :
    ∃ n : ℕ, 0 < n ∧ T ≤ a n ∧ 8 ∣ a n := by
  by_contra! h
  exact compressed_envelope_impossible h (eight_envelope h)

end GreedyEight

theorem OMA.solution : OMA.R_oeis_a372030_R1_H2_R1_H2_R1.H1 :=
  GreedyEight.arbitrarily_large_eights
