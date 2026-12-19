import OMAStatements.S_oeis_a352190
import Mathlib

/- Private staged exact-definition fragments. Not a solution declaration.
Credit: N. J. A. Sloane reports the prime-divisor occurrence and increasing-prime
facts in OEIS A352187 (https://oeis.org/A352187); DoyeonKim3604 independently
reports prior prime-debut and permutation work in LTS desk note #966104.
These facts are ingredients only, not a proof of the record conjecture. -/
namespace OMA.R_oeis_a352190_R1
open OMA.S_oeis_a352190

private theorem one_lt_gcd_of_prime {p m a : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hdm : p ∣ m) (hda : p ∣ a) : 1 < Nat.gcd m a :=
  lt_of_lt_of_le hp.one_lt
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hdm hda))

/-- The exact stated next picker is always admissible, and minimizes among
candidates obeying its selected mode (without deciding the mode for callers). -/
private theorem next_mode_spec (a b : ℕ) (xs : List ℕ) (ha : 1 < a) :
    let L := a :: b :: xs
    let F : Set ℕ := {m | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m a}
    let C : Set ℕ := {m | m ∈ F ∧ Nat.gcd m b = 1}
    next L ∈ F ∧
      (C.Nonempty → Nat.gcd (next L) b = 1) ∧
      (∀ m, m ∈ F → (C.Nonempty → Nat.gcd m b = 1) → next L ≤ m) := by
  classical
  let L := a :: b :: xs
  let F : Set ℕ := {m | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m a}
  let C : Set ℕ := {m | m ∈ F ∧ Nat.gcd m b = 1}
  have hf : F.Nonempty := by
    let m := a * (L.sum+1)
    have hm : L.sum < m := by
      have h := Nat.mul_le_mul_right (L.sum+1) (by omega : 1 ≤ a)
      rw [Nat.one_mul] at h
      dsimp [m]
      omega
    refine ⟨m, ?_⟩
    change 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m a
    refine ⟨by omega, ?_, ?_⟩
    · intro h
      exact (not_le_of_gt hm) (List.single_le_sum (fun x _ => Nat.zero_le x) m h)
    · have hda : a ∣ m := ⟨L.sum+1, rfl⟩
      exact ha.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
        (Nat.dvd_gcd hda (dvd_refl a)))
  have hnext : next L = if C.Nonempty then sInf C else sInf F := by
    change next (a :: b :: xs) = _
    unfold next
    simp only [List.getD_cons_zero, List.getD_cons_succ] <;> rfl
  change next L ∈ F ∧
    (C.Nonempty → Nat.gcd (next L) b = 1) ∧
    (∀ m, m ∈ F → (C.Nonempty → Nat.gcd m b = 1) → next L ≤ m)
  rw [hnext]
  by_cases hb : C.Nonempty
  · rw [if_pos hb]
    have hs : sInf C ∈ C := csInf_mem hb
    exact ⟨hs.1, fun _ => hs.2, fun m hm hmb => csInf_le' (show m ∈ C from ⟨hm,hmb hb⟩)⟩
  · rw [if_neg hb]
    exact ⟨csInf_mem hf, fun hc => (hb hc).elim, fun _ hm _ => csInf_le' hm⟩

/-- A prime absent as a divisor throughout the old history can only debut in
the exact next value p*q, where q is a prime divisor of the last old value. -/
private theorem prime_debut_product (a b : ℕ) (xs : List ℕ) (ha : 1 < a)
    {p : ℕ} (hp : p.Prime)
    (hfresh : ∀ x ∈ a :: b :: xs, ¬ p ∣ x)
    (hdiv : p ∣ next (a :: b :: xs)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ p ≠ q ∧ next (a :: b :: xs) = p*q := by
  let L := a :: b :: xs
  let m := next L
  let F : Set ℕ := {z | 0 < z ∧ z ∉ L ∧ 1 < Nat.gcd z a}
  let C : Set ℕ := {z | z ∈ F ∧ Nat.gcd z b = 1}
  have hn : m ∈ F ∧ (C.Nonempty → Nat.gcd m b = 1) ∧
      (∀ z, z ∈ F → (C.Nonempty → Nat.gcd z b = 1) → m ≤ z) :=
    next_mode_spec a b xs ha
  have hmf : 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m a := hn.1
  obtain ⟨q,hq,hqg⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd m a ≠ 1)
  have hqa : q ∣ a := hqg.trans (Nat.gcd_dvd_right m a)
  have hqm : q ∣ m := hqg.trans (Nat.gcd_dvd_left m a)
  have hneq : p ≠ q := fun e => hfresh a (by simp) (e.symm ▸ hqa)
  have hpqm : p*q ∣ m :=
    ((Nat.coprime_primes hp hq).mpr hneq).mul_dvd_of_dvd_of_dvd hdiv hqm
  have hpq : 0 < p*q := Nat.mul_pos hp.pos hq.pos
  have hqD : q ∣ p*q := ⟨p, Nat.mul_comm p q⟩
  have hpD : p ∣ p*q := ⟨q,rfl⟩
  have hpf : p*q ∈ F := by
    exact ⟨hpq, fun h => hfresh _ h hpD, one_lt_gcd_of_prime hq hpq hqD hqa⟩
  have hi : m ≤ p*q := hn.2.2 _ hpf (fun hc =>
    (Nat.coprime_iff_gcd_eq_one.mp
      ((Nat.coprime_iff_gcd_eq_one.mpr (hn.2.1 hc)).of_dvd_left hpqm)))
  exact ⟨q,hq,hqa,hneq,le_antisymm hi (Nat.le_of_dvd hmf.1 hpqm)⟩

/-- At p's first prime-divisor debut, the exact next step after p*q is p. -/
private theorem prime_debut_immediately (a b : ℕ) (xs : List ℕ) (ha : 1 < a)
    {p : ℕ} (hp : p.Prime)
    (hfresh : ∀ x ∈ a :: b :: xs, ¬ p ∣ x)
    (hdiv : p ∣ next (a :: b :: xs)) :
    next (next (a :: b :: xs) :: a :: b :: xs) = p := by
  obtain ⟨q,hq,hqa,hneq,he⟩ := prime_debut_product a b xs ha hp hfresh hdiv
  rw [he]
  have hpq : 1 < p*q := by
    have hh := Nat.mul_le_mul_left p (show 1 ≤ q from hq.pos)
    rw [Nat.mul_one] at hh
    exact hp.one_lt.trans_le hh
  let L := (p*q) :: a :: b :: xs
  let F : Set ℕ := {z | 0 < z ∧ z ∉ L ∧ 1 < Nat.gcd z (p*q)}
  let C : Set ℕ := {z | z ∈ F ∧ Nat.gcd z a = 1}
  have hpF : p ∈ F := by
    refine ⟨hp.pos, ?_, one_lt_gcd_of_prime hp hp.pos (dvd_refl _) ⟨q,rfl⟩⟩
    intro hm
    change p ∈ (p*q) :: a :: b :: xs at hm
    rcases List.mem_cons.mp hm with eq | hm
    · have hgt : p < p*q := by
        have hh := Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
        simpa only [Nat.mul_one] using hh
      exact (ne_of_lt hgt) eq
    · exact hfresh _ hm (dvd_refl _)
  have hpc : Nat.gcd p a = 1 :=
    Nat.coprime_iff_gcd_eq_one.mp (hp.coprime_iff_not_dvd.mpr (hfresh a (by simp)))
  have hc : C.Nonempty := ⟨p,hpF,hpc⟩
  obtain ⟨hm, hstrict, hle⟩ := next_mode_spec (p*q) a (b::xs) hpq
  change next L ∈ F at hm
  change (C.Nonempty → Nat.gcd (next L) a = 1) at hstrict
  change (∀ z, z ∈ F → (C.Nonempty → Nat.gcd z a = 1) → next L ≤ z) at hle
  have hm0 : 0 < next L ∧ next L ∉ L ∧ 1 < Nat.gcd (next L) (p*q) := hm
  obtain ⟨r,hr,hrg⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (next L) (p*q) ≠ 1)
  have hrm := hrg.trans (Nat.gcd_dvd_left (next L) (p*q))
  have hrprod := hrg.trans (Nat.gcd_dvd_right (next L) (p*q))
  have hpr : r = p := by
    rcases hr.dvd_mul.mp hrprod with h | h
    · exact ((hp.dvd_iff_eq hr.ne_one).mp h).symm
    · have hrq : r = q := ((hq.dvd_iff_eq hr.ne_one).mp h).symm
      have hra : r ∣ a := hrq.symm ▸ hqa
      have hd := Nat.dvd_gcd hrm hra
      rw [hstrict hc] at hd
      exact (hr.ne_one (Nat.dvd_one.mp hd)).elim
  change next L = p
  exact le_antisymm (hle p hpF (fun _ => hpc))
    (Nat.le_of_dvd hm0.1 (hpr ▸ hrm))


/-- No larger prime can make its divisor debut while a smaller prime is absent. -/
private theorem no_earlier_debut_larger_prime (a b : ℕ) (xs : List ℕ) (ha : 1 < a)
    {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (hrp : r < p)
    (hfreshR : ∀ x ∈ a :: b :: xs, ¬ r ∣ x)
    (hfreshP : ∀ x ∈ a :: b :: xs, ¬ p ∣ x) :
    ¬ p ∣ next (a :: b :: xs) := by
  intro hd
  obtain ⟨q,hq,hqa,_,he⟩ := prime_debut_product a b xs ha hp hfreshP hd
  let L := a :: b :: xs
  let F : Set ℕ := {z | 0 < z ∧ z ∉ L ∧ 1 < Nat.gcd z a}
  let C : Set ℕ := {z | z ∈ F ∧ Nat.gcd z b = 1}
  obtain ⟨_,hmode,hcompare⟩ := next_mode_spec a b xs ha
  change (C.Nonempty → Nat.gcd (next L) b = 1) at hmode
  change (∀ z, z ∈ F → (C.Nonempty → Nat.gcd z b = 1) → next L ≤ z) at hcompare
  have hpos : 0 < r*q := Nat.mul_pos hr.pos hq.pos
  have hrD : r ∣ r*q := ⟨q,rfl⟩
  have hqD : q ∣ r*q := ⟨r,Nat.mul_comm r q⟩
  have hcand : r*q ∈ F :=
    ⟨hpos, fun hm => hfreshR _ hm hrD, one_lt_gcd_of_prime hq hpos hqD hqa⟩
  have hco (hc : C.Nonempty) : Nat.gcd (r*q) b = 1 := by
    have hrb : Nat.Coprime r b := hr.coprime_iff_not_dvd.mpr (hfreshR b (by simp))
    have hmb : Nat.Coprime (next L) b := Nat.coprime_iff_gcd_eq_one.mpr (hmode hc)
    have hqm : q ∣ next L := by
      change q ∣ next (a :: b :: xs)
      rw [he]
      exact ⟨p,Nat.mul_comm p q⟩
    exact Nat.coprime_iff_gcd_eq_one.mp (hrb.mul_left (hmb.of_dvd_left hqm))
  have hbad := hcompare (r*q) hcand hco
  change next (a :: b :: xs) ≤ r*q at hbad
  rw [he] at hbad
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hrp hq.pos)) hbad

/- Exact official history bridge; place after next_mode_spec in the same namespace. -/
private theorem history_len (n : ℕ) : (terms n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [terms,List.length_cons,ih]

private theorem history_shape (n : ℕ) : ∃ a b : ℕ, ∃ xs : List ℕ,
    terms n = a :: b :: xs ∧ 1 < a := by
  induction n with
  | zero => exact ⟨2,1,[],rfl,by decide⟩
  | succ n ih =>
    obtain ⟨a,b,xs,hx,ha⟩ := ih
    have hh := (next_mode_spec a b xs ha).1
    change 0 < next (a::b::xs) ∧ next (a::b::xs) ∉ a::b::xs ∧
      1 < Nat.gcd (next (a::b::xs)) a at hh
    refine ⟨next (a::b::xs),a,b::xs,?_,?_⟩
    · rw [terms,hx]
    · exact hh.2.2.trans_le (Nat.gcd_le_left _ hh.1)

private theorem history_stable (m n : ℕ) (hm : m ≤ n) (j : ℕ) (hj : j < m+2) :
    (terms m).reverse.getD j 0 = (terms n).reverse.getD j 0 := by
  induction n with
  | zero =>
    have h : m = 0 := by omega
    rw [h]
  | succ n ih =>
    by_cases he : m = n+1
    · subst m
      rfl
    · have hmn : m ≤ n := by omega
      rw [ih hmn, terms, List.reverse_cons]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left]
      simpa [history_len] using show j < n+2 by omega

private theorem history_lookup (n j : ℕ) (hj : j < n+2) :
    (terms n).reverse.getD j 0 = seq (j+1) := by
  unfold seq
  rw [Nat.add_sub_cancel]
  rcases le_total n (j+1) with h | h
  · exact history_stable n (j+1) h j hj
  · exact (history_stable (j+1) n h j (by omega)).symm

private theorem history_value_mem (n j : ℕ) (hj : j < n+2) :
    seq (j+1) ∈ terms n := by
  have hj' : j < (terms n).reverse.length := by simpa [history_len] using hj
  have hl := history_lookup n j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at hl
  have hmem : seq (j+1) ∈ (terms n).reverse := List.mem_iff_getElem.mpr ⟨j,hj',hl⟩
  simpa only [List.mem_reverse] using hmem

private theorem history_mem_index (n : ℕ) {x : ℕ} (hx : x ∈ terms n) :
    ∃ j : ℕ, j < n+2 ∧ seq (j+1) = x := by
  have hr : x ∈ (terms n).reverse := by simpa using hx
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hr
  have hj' : j < n+2 := by simpa [history_len] using hj
  have h := history_lookup n j hj'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h
  exact ⟨j,hj',h.symm.trans he⟩

private theorem history_head_values (n a b : ℕ) (xs : List ℕ)
    (h : terms n = a::b::xs) :
    seq (n+2) = a ∧ seq (n+1) = b ∧ seq (n+3) = next (terms n) := by
  have hl0 := history_lookup n (n+1) (by omega)
  have hl1 := history_lookup n n (by omega)
  have hl2 := history_lookup (n+1) (n+2) (by omega)
  have rev0 : (terms n).reverse[n+1]? = (terms n)[0]? :=
    List.getElem?_reverse' (by simp [history_len, Nat.add_assoc])
  have rev1 : (terms n).reverse[n]? = (terms n)[1]? :=
    List.getElem?_reverse' (by simp [history_len, Nat.add_assoc])
  have rev2 : (terms (n+1)).reverse[n+2]? = (terms (n+1))[0]? :=
    List.getElem?_reverse' (by simp [history_len, Nat.add_assoc])
  rw [List.getD_eq_getElem?_getD, rev0, h] at hl0
  rw [List.getD_eq_getElem?_getD, rev1, h] at hl1
  rw [List.getD_eq_getElem?_getD, rev2, terms] at hl2
  exact ⟨by simpa [Nat.add_assoc] using hl0.symm,
    by simpa using hl1.symm, by simpa [Nat.add_assoc] using hl2.symm⟩

private theorem history_zero_one : seq 1 = 1 ∧ seq 2 = 2 := by
  have h := history_head_values 0 2 1 [] rfl
  exact ⟨h.2.1,h.1⟩

private theorem seq_succ_injective : Function.Injective (fun n : ℕ => seq (n+1)) := by
  have no_lt (i j : ℕ) (hij : i < j) : seq (i+1) ≠ seq (j+1) := by
    intro he
    by_cases hj : j < 2
    · have hi0 : i = 0 := by omega
      have hj1 : j = 1 := by omega
      rw [hi0,hj1,history_zero_one.1,history_zero_one.2] at he
      omega
    · let n := j-2
      obtain ⟨a,b,xs,hh,ha⟩ := history_shape n
      obtain ⟨_,_,hn⟩ := history_head_values n a b xs hh
      have hi : i < n+2 := by dsimp [n] <;> omega
      have hmem := history_value_mem n i hi
      have hjn : j+1 = n+3 := by dsimp [n]; omega
      rw [he,hjn,hn,hh] at hmem
      have hnot := (next_mode_spec a b xs ha).1
      exact hnot.2.1 hmem
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (no_lt i j hij h).elim
  · exact hij
  · exact (no_lt j i hji h.symm).elim

/- Private A352190 draft of the infinite-occurrence/prime support step.
Zero-based a, current a(n+1), previous a(n), output a(n+2).
Only official GitHub Lean check is permitted; no check here. -/

private theorem escapes_bound {a : ℕ → ℕ} (hi : Function.Injective a) (B : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, B < a n := by
  classical
  let s := (Finset.range (B+1)).biUnion fun x =>
    if h : ∃ n, a n = x then {Classical.choose h} else ∅
  refine ⟨s.sup id + 1, ?_⟩
  intro n hn
  by_contra hl
  have hc : ∃ k, a k = a n := ⟨n,rfl⟩
  have hc' : Classical.choose hc = n :=
    hi (Classical.choose_spec hc)
  have mem : n ∈ s := by
    refine Finset.mem_biUnion.mpr ⟨a n, Finset.mem_range.mpr (by omega), ?_⟩
    simp [hc,hc']
  have hs : n ≤ s.sup id := Finset.le_sup (f := id) mem
  omega

private theorem finite_divisor_hits {a : ℕ → ℕ} {q r : ℕ}
    (hi : Function.Injective a)
    (fresh : ∀ n, q ∣ a (n+1) → ¬ q ∣ a n → a (n+2) ≤ q*r)
    (fallback : ∀ n, q ∣ a n → q ∣ a (n+1) → q ∣ a (n+2) → a (n+2) ≤ q*r) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ q ∣ a n := by
  obtain ⟨N,hN⟩ := escapes_bound hi (q*r)
  have back (n : ℕ) (hn : N ≤ n) (h : q ∣ a (n+1)) : q ∣ a n := by
    by_contra hnq
    have H := fresh n h hnq
    have L := hN (n+2) (by omega)
    omega
  by_contra hc
  push_neg at hc
  have hall (n : ℕ) (hn : N ≤ n) : q ∣ a n := by
    by_contra hd
    have noLater (k : ℕ) : ¬ q ∣ a (n+k) := by
      induction k with
      | zero => simpa using hd
      | succ k ih =>
        intro h
        exact ih (back (n+k) (by omega) (by simpa [Nat.add_assoc] using h))
    obtain ⟨m,hm,hmq⟩ := hc n
    exact noLater (m-n) (by simpa [Nat.add_sub_of_le hm] using hmq)
  have H := fallback N (hall N (by omega)) (hall (N+1) (by omega)) (hall (N+2) (by omega))
  have L := hN (N+2) (by omega)
  omega

private theorem all_primes_enter_from_greedy {a : ℕ → ℕ}
    (hi : Function.Injective a) (ha : ∀ n, 1 < a (n+1))
    (ordered : ∀ r p : ℕ, r.Prime → p.Prime → r < p →
      (∃ n, p ∣ a n) → ∃ n, r ∣ a n)
    (bound : ∀ r : ℕ, r.Prime → (∀ n, ¬ r ∣ a n) → ∀ q : ℕ, q.Prime →
      (∀ n, q ∣ a (n+1) → ¬ q ∣ a n → a (n+2) ≤ q*r) ∧
      (∀ n, q ∣ a n → q ∣ a (n+1) → q ∣ a (n+2) → a (n+2) ≤ q*r)) :
    ∀ r : ℕ, r.Prime → ∃ n, r ∣ a n := by
  classical
  intro r hr
  by_contra hrmissing
  have none (n : ℕ) : ¬ r ∣ a n := fun h => hrmissing ⟨n,h⟩
  let ps := (Finset.range (r+1)).filter Nat.Prime
  let N (q : ℕ) : ℕ := if hq : q.Prime then
    Classical.choose (finite_divisor_hits hi (bound r hr none q hq).1 (bound r hr none q hq).2)
    else 0
  let n := ps.sup N + 1
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (show a n ≠ 1 by
    have h := ha (n-1)
    have hN : n-1+1=n := by dsimp [n] <;> omega
    rw [hN] at h
    omega)
  have hpr : p ≤ r := by
    by_contra h
    exact hrmissing (ordered r p hr hp (by omega) ⟨n,hpa⟩)
  have hpm : p ∈ ps := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩
  have hn : N p ≤ n := by
    have h := Finset.le_sup hpm (f := N)
    dsimp [n]
    omega
  have H := Classical.choose_spec
    (finite_divisor_hits hi (bound r hr none p hp).1 (bound r hr none p hp).2)
  exact H n (by simpa [N,hp] using hn) hpa

/- The hypotheses fresh/fallback instantiate with unused q*r if r is a
missing prime divisor; strict admissibility when q starts a block; when
all three terms share q the chosen branch cannot be strict. -/

/- Insert after the exact history and abstract all-primes pieces, same namespace. -/
private theorem all_primes_divide_official_sequence :
    ∀ r : ℕ, r.Prime → ∃ n : ℕ, r ∣ seq (n+1) := by
  let A (n : ℕ) := seq (n+1)
  change ∀ r : ℕ, r.Prime → ∃ n : ℕ, r ∣ A n
  have injective : Function.Injective A := seq_succ_injective
  have hA₀ : A 0 = 1 := history_zero_one.1
  have hA₁ : A 1 = 2 := history_zero_one.2
  have shift (n : ℕ) : ∃ a b : ℕ, ∃ xs : List ℕ,
      terms n = a::b::xs ∧ 1 < a ∧ A (n+1) = a ∧ A n = b ∧
        A (n+2) = next (a::b::xs) := by
    obtain ⟨a,b,xs,h,ha⟩ := history_shape n
    obtain ⟨h₀,h₁,h₂⟩ := history_head_values n a b xs h
    refine ⟨a,b,xs,h,ha,?_,h₁,?_⟩
    · simpa only [A,Nat.add_assoc] using h₀
    · simpa only [A,Nat.add_assoc,h] using h₂
  have hA (n : ℕ) : 1 < A (n+1) := by
    obtain ⟨a,_,_,_,ha,hx,_⟩ := shift n
    simpa only [hx] using ha
  have ordered (r p : ℕ) (hr : r.Prime) (hp : p.Prime) (h : r < p)
      (hpOcc : ∃ n, p ∣ A n) : ∃ n, r ∣ A n := by
    classical
    let n := Nat.find hpOcc
    have hpn : p ∣ A n := Nat.find_spec hpOcc
    have n2 : 2 ≤ n := by
      by_contra hn
      have opt : n = 0 ∨ n = 1 := by omega
      rcases opt with h0 | h1
      · rw [h0,hA₀] at hpn
        exact hp.ne_one (Nat.dvd_one.mp hpn)
      · rw [h1,hA₁] at hpn
        have hp2 := Nat.le_of_dvd (by decide : 0 < 2) hpn
        have := hr.two_le
        omega
    let j := n-2
    have hj : j+2=n := by dsimp [j]; omega
    obtain ⟨a,b,xs,ht,ha,_,_,hm⟩ := shift j
    have hfreshP (x : ℕ) (hx : x ∈ a::b::xs) : ¬ p ∣ x := by
      rw [← ht] at hx
      obtain ⟨i,hi,hi'⟩ := history_mem_index j hx
      exact hi' ▸ Nat.find_min hpOcc (show i < n by omega)
    by_contra hNo
    have hfreshR (x : ℕ) (hx : x ∈ a::b::xs) : ¬ r ∣ x := by
      rw [← ht] at hx
      obtain ⟨i,_,hi'⟩ := history_mem_index j hx
      intro hd
      exact hNo ⟨i, by change r ∣ seq (i+1); rw [hi']; exact hd⟩
    have hAfter : p ∣ next (a::b::xs) := by rw [← hm,hj]; exact hpn
    exact no_earlier_debut_larger_prime a b xs ha hr hp h hfreshR hfreshP hAfter
  have bound (r : ℕ) (hr : r.Prime) (none : ∀ n, ¬ r ∣ A n)
      (q : ℕ) (hq : q.Prime) :
      (∀ n, q ∣ A (n+1) → ¬ q ∣ A n → A (n+2) ≤ q*r) ∧
      (∀ n, q ∣ A n → q ∣ A (n+1) → q ∣ A (n+2) → A (n+2) ≤ q*r) := by
    have work (n : ℕ) : (q ∣ A (n+1) → ¬ q ∣ A n → A (n+2) ≤ q*r) ∧
        (q ∣ A n → q ∣ A (n+1) → q ∣ A (n+2) → A (n+2) ≤ q*r) := by
      obtain ⟨a,b,xs,ht,ha,h₀,h₁,h₂⟩ := shift n
      rw [h₀,h₁,h₂]
      let L := a::b::xs
      let F : Set ℕ := {z | 0 < z ∧ z ∉ L ∧ 1 < Nat.gcd z a}
      let C : Set ℕ := {z | z ∈ F ∧ Nat.gcd z b = 1}
      obtain ⟨_,hstrict,hmin⟩ := next_mode_spec a b xs ha
      change (C.Nonempty → Nat.gcd (next L) b = 1) at hstrict
      change (∀ z, z ∈ F → (C.Nonempty → Nat.gcd z b = 1) → next L ≤ z) at hmin
      have hrb : ¬ r ∣ b := h₁ ▸ none n
      have rh : r ∣ q*r := ⟨q,Nat.mul_comm q r⟩
      have qh : q ∣ q*r := ⟨r,rfl⟩
      have hqrpos : 0 < q*r := Nat.mul_pos hq.pos hr.pos
      have hCand (hqa : q ∣ a) : q*r ∈ F := by
        refine ⟨hqrpos,?_,one_lt_gcd_of_prime hq hqrpos qh hqa⟩
        intro hmem
        change q*r ∈ a::b::xs at hmem
        rw [← ht] at hmem
        obtain ⟨i,_,hi⟩ := history_mem_index n hmem
        exact none i (by change r ∣ seq (i+1); rw [hi]; exact rh)
      constructor
      · intro hqa hqb
        refine hmin _ (hCand hqa) (fun _ => ?_)
        exact Nat.coprime_iff_gcd_eq_one.mp
          ((hq.coprime_iff_not_dvd.mpr hqb).mul_left (hr.coprime_iff_not_dvd.mpr hrb))
      · intro hqb hqa hqm
        refine hmin _ (hCand hqa) (fun hc => ?_)
        have hh := Nat.dvd_gcd hqm hqb
        rw [hstrict hc] at hh
        exact (hq.ne_one (Nat.dvd_one.mp hh)).elim
    exact ⟨fun n => (work n).1, fun n => (work n).2⟩
  exact all_primes_enter_from_greedy injective hA ordered bound

/- Exact positive first occurrences and chronology; insert after all_primes_divide_official_sequence. -/
private theorem pos_from_seq {i x : ℕ} (hi : 1 ≤ i) (hix : seq i = x) : pos x = i := by
  unfold pos
  have hm : i ∈ {j : ℕ | 1 ≤ j ∧ seq j = x} := ⟨hi,hix⟩
  apply le_antisymm (csInf_le' hm)
  apply le_csInf ⟨i,hm⟩
  intro j hj
  have hei : (i-1)+1=i := by omega
  have hej : (j-1)+1=j := by have h := hj.1; omega
  have he : seq ((i-1)+1) = seq ((j-1)+1) := by rw [hei,hej,hix,hj.2]
  have hh : i-1=j-1 := seq_succ_injective he
  omega

private theorem pos_one_two : pos 1 = 1 ∧ pos 2 = 2 :=
  ⟨pos_from_seq (by decide) history_zero_one.1, pos_from_seq (by decide) history_zero_one.2⟩

private theorem later_prime_debut_positions (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hex : ∃ i : ℕ, p ∣ seq (i+1)) :
    ∃ n : ℕ, Nat.find hex = n+2 ∧ pos p = n+4 ∧
      ∀ r : ℕ, r.Prime → r < p → ∃ j < n+2, r ∣ seq (j+1) := by
  classical
  let i := Nat.find hex
  have hi : p ∣ seq (i+1) := Nat.find_spec hex
  have iLarge : 2 ≤ i := by
    by_contra h
    have casesi : i=0 ∨ i=1 := by omega
    rcases casesi with h0 | h1
    · rw [h0, show 0+1 = (1 : ℕ) by rfl, history_zero_one.1] at hi
      exact hp.ne_one (Nat.dvd_one.mp hi)
    · rw [h1, show 1+1 = (2 : ℕ) by rfl, history_zero_one.2] at hi
      exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide : 0 < 2) hi)
  let n := i-2
  have in2 : i=n+2 := by dsimp [n]; omega
  obtain ⟨a,b,xs,hs,ha⟩ := history_shape n
  have hn := (history_head_values n a b xs hs).2.2
  have hpm : p ∣ next (a::b::xs) := by
    change p ∣ seq (i+1) at hi
    rw [in2, Nat.add_assoc,hn,hs] at hi
    exact hi
  have freshP (x : ℕ) (hx : x ∈ a::b::xs) : ¬ p ∣ x := by
    rw [← hs] at hx
    obtain ⟨j,hj,hjx⟩ := history_mem_index n hx
    exact hjx ▸ Nat.find_min hex (show j < i by omega)
  have hm := prime_debut_immediately a b xs ha hp freshP hpm
  have hn' := (history_head_values (n+1) (next (a::b::xs)) a (b::xs)
    (by rw [terms,hs])).2.2
  have hN : seq (n+4) = p := by
    rw [show n+4 = (n+1)+3 by omega,hn',terms,hs,hm]
  refine ⟨n,in2,pos_from_seq (by omega) hN,?_⟩
  intro r hr hrp
  by_contra hnone
  have freshR (x : ℕ) (hx : x ∈ a::b::xs) : ¬ r ∣ x := by
    rw [← hs] at hx
    obtain ⟨j,hj,hjx⟩ := history_mem_index n hx
    intro h
    exact hnone ⟨j,hj,hjx.symm ▸ h⟩
  exact no_earlier_debut_larger_prime a b xs ha hr hp hrp freshR freshP hpm

private theorem pos_prime_ge_two {p : ℕ} (hp : p.Prime) : 2 ≤ pos p := by
  by_cases h : p = 2
  · simp [h,pos_one_two.2]
  · have h₂ := hp.two_le
    obtain ⟨n,_,hn,_⟩ := later_prime_debut_positions p hp (by omega)
      (all_primes_divide_official_sequence p hp)
    omega

private theorem pos_prime_strict {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (h : r < p) :
    pos r < pos p := by
  classical
  have hr₂ := hr.two_le
  let exP := all_primes_divide_official_sequence p hp
  obtain ⟨n,_,hn,hprev⟩ := later_prime_debut_positions p hp (by omega) exP
  by_cases he : r=2
  · rw [he,pos_one_two.2,hn]
    omega
  · let exR := all_primes_divide_official_sequence r hr
    obtain ⟨m,hmPos,hm,_⟩ := later_prime_debut_positions r hr (by omega) exR
    obtain ⟨j,hj,hd⟩ := hprev r hr h
    have hmin := Nat.find_min' exR hd
    rw [hmPos] at hmin
    omega

/-- Every even composite appears earlier than some smaller prime
(or is absent, in which case its official position is zero). -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → Even n →
  ∃ q : ℕ, q.Prime ∧ q < n ∧ pos n < pos q

/-- Every odd composite appears earlier than some smaller prime
(or is absent, in which case its official position is zero). -/
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → Odd n →
  ∃ q : ℕ, q.Prime ∧ q < n ∧ pos n < pos q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352190.main := by
  intro hEven hOdd n hn
  have composite (m : ℕ) (hm : 1 < m) (hmp : ¬ m.Prime) :
      ∃ q : ℕ, q.Prime ∧ q < m ∧ pos m < pos q :=
    (Nat.even_or_odd m).elim (hEven m hm hmp) (hOdd m hm hmp)
  constructor
  · intro hrec
    by_cases hOne : n = 1
    · exact Or.inl hOne
    · by_cases hP : n.Prime
      · exact Or.inr hP
      · obtain ⟨q,hq,hqn,hpos⟩ := composite n (by omega) hP
        exact (not_lt_of_ge (hrec q (by have := hq.two_le; omega) hqn).le hpos).elim
  · rintro (rfl | hp)
    · intro m hm hm1
      omega
    · intro m hm hmn
      by_cases hOne : m = 1
      · rw [hOne,pos_one_two.1]
        exact lt_of_lt_of_le (by decide : 1 < 2) (pos_prime_ge_two hp)
      · by_cases hP : m.Prime
        · exact pos_prime_strict hP hp hmn
        · obtain ⟨q,hq,hqm,hpos⟩ := composite m (by omega) hP
          exact hpos.trans (pos_prime_strict hq hp (hqm.trans hmn))

end OMA.R_oeis_a352190_R1
