import OMAStatements.S_oeis_a395970
import Mathlib

/-! A395970: reduce square avoidance to a reusable exchange of a future
neighbour and a search on finite prefixes for which no such exchange is possible.

The finite-prefix viewpoint is due to @Air-crypto and @vick33. @rothsa used
a counting bound to find an exchangeable label. Here lexicographic minimality
also forces an exchangeable label when a prime occurs privately beside any
composite cofactor, irrespective of the number of other primes in that term.
The overlap condition below concerns every continuation and every old owner.
-/
namespace OMA.R_oeis_a395970_R3
open OMA.S_oeis_a395970

/-- If a smaller nonprime replacement has exactly the same neighbours as the old
entry, it preserves every degree, including the degrees at the other indices. -/
theorem valid_replace {f : ℕ → ℕ} (h : Valid f) (i b : ℕ)
    (hb : 0 < b ∧ ¬ b.Prime)
    (edges : ∀ j, j ≠ i → (1 < Nat.gcd (f j) b ↔ 1 < Nat.gcd (f j) (f i))) :
    Valid (Function.update f i b) := by
  constructor
  · intro j
    by_cases e : j = i
    · subst j; simpa using hb
    · simpa [Function.update_of_ne e] using h.1 j
  · intro j
    rw [← h.2 j]
    congr 1
    ext k
    change (k ≠ j ∧ _) ↔ (k ≠ j ∧ _)
    by_cases ek : k = j
    · simp [ek]
    by_cases ej : j = i
    · subst j
      simpa [Function.update_of_ne ek, ek] using edges k ek
    by_cases ei : k = i
    · subst k
      simpa [Function.update_of_ne ej, Nat.gcd_comm b, Nat.gcd_comm (f i), ek] using edges j ej
    simp [Function.update_of_ne ei, Function.update_of_ne ej]

/-- In any valid continuation of a least prefix, deleting prime factors to
obtain a cheaper nonprime must lose at least one specific neighbour. -/
theorem exclusive_neighbor {a f : ℕ → ℕ} (least : IsLexEarliest a)
    (valid : Valid f) (i b : ℕ) (past : ∀ j, j ≤ i → f j = a j)
    (hb : 0 < b ∧ ¬ b.Prime) (hlt : b < f i) (dvd : b ∣ f i) :
    ∃ j, j ≠ i ∧ 1 < Nat.gcd (f j) (f i) ∧ Nat.Coprime (f j) b := by
  by_contra! no
  have edges j (hj : j ≠ i) : 1 < Nat.gcd (f j) b ↔ 1 < Nat.gcd (f j) (f i) := by
    constructor
    · intro hp
      have d : Nat.gcd (f j) b ∣ Nat.gcd (f j) (f i) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left ..) (dvd_trans (Nat.gcd_dvd_right ..) dvd)
      exact lt_of_lt_of_le hp (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (valid.1 j).1) d)
    · intro hp
      have hn := no j hj hp
      have hpos := Nat.gcd_pos_of_pos_left b (valid.1 j).1
      change Nat.gcd (f j) b ≠ 1 at hn
      omega
  have mem : b ∈ {v : ℕ | ∃ g, Valid g ∧ (∀ j, j < i → g j = a j) ∧ g i = v} := by
    exact ⟨_, valid_replace valid i b hb edges, fun j hj => by
      simpa [Function.update_of_ne hj.ne] using past j hj.le, Function.update_self ..⟩
  have bound := Nat.sInf_le mem
  rw [← least i, ← past i le_rfl] at bound
  omega



/-- If an old value is r times a cheaper nonprime b, and no other value in
the prefix has factor r, every valid continuation must use r again beyond
the prefix, at a term coprime to b. -/
theorem future_private_hit {a f : ℕ → ℕ} (least : IsLexEarliest a)
    (valid : Valid f) {n i r b : ℕ} (hi : i < n)
    (past : ∀ j, j < n → f j = a j) (hr : r.Prime)
    (old : f i = r * b) (hb : 0 < b ∧ ¬ b.Prime)
    (privateFactor : ∀ j < n, j ≠ i → ¬ r ∣ a j) :
    ∃ j, n ≤ j ∧ r ∣ f j ∧ Nat.Coprime (f j) b := by
  have hlt : b < f i := by rw [old]; nlinarith [hr.one_lt]
  obtain ⟨j, hji, share, cop⟩ := exclusive_neighbor least valid i b
    (fun k hk => past k (hk.trans_lt hi)) hb hlt (old ▸ dvd_mul_left ..)
  have div : r ∣ f j := by
    by_contra h
    have c : Nat.Coprime (f j) r := (hr.coprime_iff_not_dvd.mpr h).symm
    have both := Nat.Coprime.mul_right c cop
    rw [old,both.gcd_eq_one] at share
    omega
  exact ⟨j, le_of_not_gt (fun hj => privateFactor j hj hji (past j hj ▸ div)), div, cop⟩


/-- Moving an old prime to the next entry. The future multiple at j touches
each old owner of r through r alone. A fresh prime supplies the rest of the
degree required at index n. This lemma does not assume greedy minimality. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (n j r p : ℕ), Valid f → n ≤ j → r.Prime → p.Prime →
    (∃ i < n, r ∣ f i) → (∀ i < n, ¬ p ∣ f i) → r ∣ f j →
    (∀ i < n, r ∣ f i → ∀ q, q.Prime → q ∣ f i → q ∣ f j → q = r) →
    ∃ g, Valid g ∧ (∀ i < n, g i = f i) ∧ g n = r*p

/-- The residual finite-prefix problem. In these prefixes every possible
future occurrence of a cheaper old prime also shares a second prime with
one of its owners. A cheaper private prime next to a composite cofactor is
already excluded by the exchange argument. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n p : ℕ), 1 < n → p.Prime →
    (∀ i < n, ¬ p ∣ a i) →
    (∃ f, Valid f ∧ ∀ i < n, f i = a i) →
    (∀ i < n, ∀ f, Valid f → (∀ k < i, f k = a k) → a i ≤ f i) →
    (∀ i < n, ∀ r b, r.Prime → r < p → 0 < b → ¬ b.Prime → a i = r*b →
      ∃ k < n, k ≠ i ∧ r ∣ a k) →
    (∀ f, Valid f → (∀ i < n, f i = a i) → ∀ r < p, r.Prime →
      (∃ i < n, r ∣ a i) → ∀ j ≥ n, r ∣ f j →
      ∃ i < n, r ∣ a i ∧ ∃ q, q.Prime ∧ q ∣ a i ∧ q ∣ f j ∧ q ≠ r) →
    ∃ g, Valid g ∧ (∀ i < n, g i = a i) ∧ g n < p^2

private theorem fresh_at_square {f : ℕ → ℕ} (hf : Valid f) {n p : ℕ}
    (hp : p.Prime) (sq : f n = p^2) {i : ℕ} (hi : i < n) : ¬p ∣ f i := by
  classical
  intro hpi
  let N := fun k => {j : ℕ | j ≠ k ∧ 1 < (f j).gcd (f k)}
  have card (k : ℕ) : (insert k (N k)).encard = (k:ℕ∞)+1 := by
    rw [Set.encard_insert_of_notMem (by simp [N])]
    exact congrArg (·+1) (hf.2 k)
  have sub : insert n (N n) ⊆ insert i (N i) := by
    intro j hj
    by_cases e : j = i
    · exact Or.inl e
    right
    refine ⟨e,?_⟩
    have hd : p ∣ f j := by
      rcases hj with h | h
      · rw [h,sq]; exact dvd_pow_self p (by decide)
      · have hg := h.2
        obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (by omega : (f j).gcd (f n) ≠ 1)
        have d := hqd.trans (Nat.gcd_dvd_right ..)
        rw [sq] at d
        have ep := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow d)
        exact ep ▸ hqd.trans (Nat.gcd_dvd_left ..)
    exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hf.1 j).1) (Nat.dvd_gcd hd hpi))
  have h := Set.encard_le_encard sub
  rw [card,card] at h
  exact (by exact_mod_cast (show ¬ n+1 ≤ i+1 by omega) : ¬ (n:ℕ∞)+1 ≤ (i:ℕ∞)+1) h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395970.main := by
  classical
  intro exchange residual a least n hn
  rintro ⟨p,hp,sq⟩
  have minimal (i : ℕ) {f : ℕ → ℕ} (hf : Valid f) (past : ∀ j < i, f j = a j) :
      a i ≤ f i := by
    rw [least i]
    exact Nat.sInf_le ⟨f,hf,past,rfl⟩
  let S := {v : ℕ | ∃ f, Valid f ∧ (∀ j < n, f j = a j) ∧ f n = v}
  have nonempty : S.Nonempty := by
    by_contra! empty
    have az : a n = 0 := by simpa [S,empty] using least n
    exact (pow_ne_zero 2 hp.ne_zero) (sq.symm.trans az)
  have mem := Nat.sInf_mem nonempty
  rw [← show a n = sInf S from least n] at mem
  obtain ⟨F,hF,pastF,atF⟩ := mem
  have fresh (i) (hi : i < n) : ¬p ∣ a i := by
    rw [← pastF i hi]; exact fresh_at_square hF hp (atF.trans sq) hi
  have blocked (f : ℕ → ℕ) (hf : Valid f) (past : ∀ i < n, f i = a i)
      (r) (hrp : r < p) (hr : r.Prime) (owner : ∃ i < n, r ∣ a i)
      (j) (hj : n ≤ j) (hrj : r ∣ f j) :
      ∃ i < n, r ∣ a i ∧ ∃ q, q.Prime ∧ q ∣ a i ∧ q ∣ f j ∧ q ≠ r := by
    by_contra! no
    obtain ⟨t,ht,hrt⟩ := owner
    obtain ⟨g,hg,pg,vg⟩ := exchange f n j r p hf hj hr hp
      ⟨t,ht,past t ht ▸ hrt⟩ (fun i hi => past i hi ▸ fresh i hi) hrj (by
        intro i hi hri q hq hqi hqj
        exact no i hi (past i hi ▸ hri) q hq (past i hi ▸ hqi) hqj)
    have h := minimal n hg (fun i hi => (pg i hi).trans (past i hi))
    rw [sq,vg,pow_two] at h
    exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right hrp hp.pos)) h
  have reused (i) (hi : i < n) (r b) (hr : r.Prime) (hrp : r < p) (hb : 0 < b)
      (hbp : ¬b.Prime) (factor : a i = r*b) : ∃ k < n, k ≠ i ∧ r ∣ a k := by
    by_contra! priv
    obtain ⟨j,hj,hrj,hcop⟩ := future_private_hit least hF hi pastF hr ((pastF i hi).trans factor)
      ⟨hb,hbp⟩ priv
    obtain ⟨k,hk,hrk,q,hq,hqk,hqj,hqr⟩ := blocked F hF pastF r hrp hr
      ⟨i,hi,factor ▸ dvd_mul_right ..⟩ j hj hrj
    have eq : k=i := by by_contra e; exact priv k hk e hrk
    rw [eq,factor] at hqk
    rcases hq.dvd_mul.mp hqk with d|d
    · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp d)
    · exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqj d)
  obtain ⟨g,hg,pg,small⟩ := residual a n p hn hp fresh ⟨F,hF,pastF⟩
    (fun i _ f hf pf => minimal i hf pf) reused blocked
  exact (not_lt_of_ge (sq ▸ minimal n hg pg)) small

end OMA.R_oeis_a395970_R3
