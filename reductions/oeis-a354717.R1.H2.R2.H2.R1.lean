import OMAReductions.R_oeis_a354717_R1_H2_R2
import Mathlib.Data.Nat.Sqrt

/-!
# A354717: a sparse graph test for growth at shared-prime slots

H1 tests only downward moves ending at another multiple of the same
prime or at a slot with two such parents. H2 uses a graph on primes:
a large p has few larger neighbours q up to 2p in mixed windows where
the later value has bounded coefficient. There is no size restriction
on the earlier value, and arbitrarily many repetitions of a neighbour
are allowed. H3 is ordinary prime supply, implied by the prime
number theorem for fixed ratios. These inputs remain hypotheses.

At the earliest nearby pair cp,bp with a bounded end coefficient, H1
forces a rise. Select q just above p outside the neighbourhood of p.
The cheaper cq is legal at bp and so was used. It cannot be between
the endpoints for more than three choices of q. Before cp it would
have admitted the substitution cp, unless a still earlier pair for q
or a mixed window linking p and q existed. The induction runs on time,
simultaneously over the primes. The resulting bound holds at every slot.

Source: https://oeis.org/A354717. Uses the greedy rule from #163027
and addresses the first-slot hypothesis of #304114. Develops the
one-sided approach of the A354717 research note 2922051.
-/

namespace OMA.R_oeis_a354717_R1_H2_R2_H2_R1
open OMA.S_oeis_a354717 Finset

/-- A full prime of loss is forbidden only on two kinds of core moves. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ D : ℕ, ∃ B : ℕ, ∀ p > B, Nat.Prime p →
    ∀ i j : ℕ, i < j → j ≤ i+3 → i%4 ≠ 0 → j%4 ≠ 0 →
      p ∣ a i → a j ≤ D*p →
      (p ∣ a j ∨ ∀ k < j, j ≤ k+3 → k%4 ≠ 0 → p ∣ a k) →
      a i < a j + p

/-- Only distinct prime neighbours in mixed windows count. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ D : ℕ, ∃ B : ℕ, ∀ p > B, Nat.Prime p →
    ∀ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q ∧ p < q ∧ q ≤ 2*p ∧
      ∃ i j, i < j ∧ j ≤ i+3 ∧ (i%4 = 0 ∨ j%4 = 0) ∧
        ((p ∣ a i ∧ q ∣ a j ∧ a j ≤ D*q) ∨
         (q ∣ a i ∧ p ∣ a j ∧ a j ≤ D*p))) → S.card ≤ Nat.sqrt p

/-- A sequence-independent supply of short interval primes. -/
def H3 : Prop :=
  ∀ D : ℕ, 0 < D → ∃ B : ℕ, ∀ p > B, Nat.Prime p →
    ∃ S : Finset ℕ, Nat.sqrt p + 3 < S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ p < q ∧ D*q < (D+1)*p

variable {a : ℕ → ℕ} {i j k l r t p q c b D B : ℕ}

lemma initial (ha : LexLeast a) (hi : i < 4) : a i ≤ 6 := by
  rw [FourCoprime.unique ha]
  have z : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases z with h|h|h|h <;> subst i <;> rw [FourCoprime.start (by decide)] <;> decide

lemma firstOne (ha : LexLeast a) : a 0 = 1 := by
  rw [FourCoprime.unique ha]
  exact FourCoprime.start (by decide : 0 < 4)

lemma placed (ha : LexLeast a) (h : 4 ≤ j) (hc : 0 < c)
    (lt : c < a j) (ok : ∀ t < j, j ≤ t+3 →
      ((a t).Coprime c ↔ t%4 = 0 ∨ j%4 = 0)) :
    ∃ t < j, a t = c := by
  rw [FourCoprime.unique ha] at lt ok ⊢
  by_contra! notused
  exact lt.not_ge (FourCoprime.least_admissible h hc notused ok)

lemma corePair (ha : LexLeast a) (hp : p.Prime)
    (ij : i < j) (near : j ≤ i+3) (pi : p ∣ a i) (pj : p ∣ a j) :
    i%4 ≠ 0 ∧ j%4 ≠ 0 := by
  have h := Nat.not_coprime_of_dvd_of_dvd hp.one_lt pi pj
  exact not_or.mp (fun bad => h ((FourCoprime.local_rule ha.1 (firstOne ha) ij near).mpr bad))

lemma hits (ha : LexLeast a) (ci : i%4 ≠ 0) (cj : j%4 ≠ 0)
    (ne : i ≠ j) (le : i ≤ j+3) (ge : j ≤ i+3) : ¬ (a i).Coprime (a j) := by
  intro cp
  rcases lt_or_gt_of_ne ne with h|h
  · exact ((FourCoprime.local_rule ha.1 (firstOne ha) h ge).mp cp).elim ci cj
  · exact ((FourCoprime.local_rule ha.1 (firstOne ha) h le).mp cp.symm).elim cj ci

lemma intervening (lo : 4 ≤ j) (i : ℕ) :
    ∃ t < j, j ≤ t+3 ∧ t%4 ≠ 0 ∧ t ≠ i := by
  by_cases h : (j-1)%4 ≠ 0 ∧ j-1 ≠ i
  · exact ⟨j-1,by omega,by omega,h⟩
  by_cases g : (j-2)%4 ≠ 0 ∧ j-2 ≠ i
  · exact ⟨j-2,by omega,by omega,g⟩
  exact ⟨j-3,by omega,by omega,by omega,by omega⟩

/-- Every other core parent hits c, even if cp was two core steps ago. -/
lemma consume (ha : LexLeast a) (hp : p.Prime) (hq : q.Prime)
    (ij : i < j) (near : j ≤ i+3) (lo : 4 ≤ j) (ci : i%4 ≠ 0) (cj : j%4 ≠ 0)
    (eq : a i = c*p) (only : ∀ r < j, j ≤ r+3 → r ≠ i → ¬p ∣ a r)
    (clear : ∀ r < j, j ≤ r+3 → r%4 = 0 → ¬q ∣ a r) (lt : c*q < a j) :
    ∃ t < j, a t = c*q := by
  have other (r : ℕ) (rj : r < j) (jr : j ≤ r+3) (cr : r%4 ≠ 0)
      (ne : r ≠ i) : ¬ (a r).Coprime c := by
    have h := hits ha cr ci ne (by omega) (by omega)
    rw [eq,Nat.coprime_mul_iff_right] at h
    exact fun cp => h ⟨cp,(hp.coprime_iff_not_dvd.mpr (only r rj jr ne)).symm⟩
  obtain ⟨v,vj,jv,cv,vi⟩ := intervening lo i
  have big : 1 < c := by
    have pos := ha.1.2.1 i
    have no := other v vj jv cv vi
    by_contra! bad
    have cc : c = 0 ∨ c = 1 := by omega
    rcases cc with rfl|rfl
    · simp [eq] at pos
    · exact no (Nat.coprime_one_right _)
  have ok (r : ℕ) (rj : r < j) (jr : j ≤ r+3) :
      ((a r).Coprime (c*q) ↔ r%4 = 0 ∨ j%4 = 0) := by
    rw [Nat.coprime_mul_iff_right]
    by_cases z : r%4 = 0
    · have ri : r ≠ i := by rintro rfl;contradiction
      have cp : (a r).Coprime (a i) := by
        rcases lt_or_gt_of_ne ri with h|h
        · exact (FourCoprime.local_rule ha.1 (firstOne ha) h (by omega)).mpr (.inl z)
        · exact ((FourCoprime.local_rule ha.1 (firstOne ha) h (by omega)).mpr (.inr z)).symm
      rw [eq,Nat.coprime_mul_iff_right] at cp
      exact iff_of_true ⟨cp.1,(hq.coprime_iff_not_dvd.mpr (clear r rj jr z)).symm⟩ (.inl z)
    apply iff_of_false _ (not_or.mpr ⟨z,cj⟩)
    intro cp
    by_cases ri : r = i
    · subst r
      exact Nat.not_coprime_of_dvd_of_dvd big (eq.symm ▸ dvd_mul_right c p : c ∣ a i)
        (dvd_refl c) cp.1
    exact other r rj jr z ri cp.1
  obtain ⟨t,tj,et⟩ := placed ha lo (Nat.mul_pos (by omega) hq.pos) lt ok
  exact ⟨t,tj,et⟩

/-- Undo a probe q consumed before cp. Since no prior q-pair can
end at cq, the only possible blocker is a p in the opposite phase. -/
lemma blocker (ha : LexLeast a) (hp : p.Prime) (hq : q.Prime)
    (ti : t < i) (lo : 4 ≤ t) (ai : a i = c*p) (at' : a t = c*q)
    (pq : p < q) (clear : ∀ r < t, t ≤ r+3 → ¬ q ∣ a r) :
    ∃ r < t, t ≤ r+3 ∧ (r%4 = 0 ∨ t%4 = 0) ∧ p ∣ a r := by
  by_contra! none
  have pc : 0 < c := Nat.pos_of_ne_zero (fun e => by
    have v := ha.1.2.1 i
    simp [ai,e] at v)
  have cheaper : c*p < a t := at'.symm ▸ Nat.mul_lt_mul_of_pos_left pq pc
  have ok (r : ℕ) (rt : r < t) (tr : t ≤ r+3) :
      ((a r).Coprime (c*p) ↔ r%4 = 0 ∨ t%4 = 0) := by
    have h : (a r).Coprime (a t) ↔ r%4 = 0 ∨ t%4 = 0 :=
      FourCoprime.local_rule ha.1 (firstOne ha) rt tr
    rw [at',Nat.coprime_mul_iff_right] at h
    rw [Nat.coprime_mul_iff_right]
    exact ⟨fun cp => h.mp ⟨cp.1,(hq.coprime_iff_not_dvd.mpr (clear r rt tr)).symm⟩,
      fun z => ⟨(h.mpr z).1,(hp.coprime_iff_not_dvd.mpr (none r rt tr z)).symm⟩⟩
  obtain ⟨s,st,es⟩ := placed ha lo (Nat.mul_pos pc hp.pos) cheaper ok
  exact (st.trans ti).ne (ha.1.1 (es.trans ai.symm))

lemma room (hd : 0 < D) (hc : c < b) (bd : b ≤ D)
    (pq : p < q) (win : D*q < (D+1)*p) : c*q < b*p ∧ q ≤ 2*p := by
  rw [add_mul,one_mul] at win
  have mp := Nat.mul_le_mul_left D pq.le
  have gap : D*(q-p) < p := by rw [Nat.mul_sub];omega
  have w := (Nat.mul_le_mul_right (q-p) (hc.le.trans bd)).trans_lt gap
  have e := Nat.mul_le_mul_right p hc
  rw [Nat.mul_sub] at w
  rw [Nat.succ_mul] at e
  have := (Nat.le_mul_of_pos_left (q-p) hd).trans_lt gap
  omega

/-- Distinct probes used in the final window occupy distinct positions. -/
lemma recent (a : ℕ → ℕ) (S : Finset ℕ) (pc : 0 < c)
    (h : ∀ q ∈ S, ∃ t < j, j ≤ t+3 ∧ a t = c*q) : S.card ≤ 3 := by
  choose! f good using h
  rw [← card_range 3]
  apply card_le_card_of_injOn (fun q => j - f q - 1)
  · intro q hq
    obtain ⟨lt,le,_⟩ := good q hq
    change j - f q - 1 ∈ range 3
    rw [mem_range]
    omega
  · intro q hq v hv e
    obtain ⟨l,_,u⟩ := good q hq
    obtain ⟨m,_,w⟩ := good v hv
    change j - f q - 1 = j - f v - 1 at e
    have eq : f q = f v := by omega
    exact Nat.eq_of_mul_eq_mul_left pc (u.symm.trans ((congrArg a eq).trans w))

lemma coeff (dv : p ∣ a i) (lt : a i < D*p+p) :
    a i ≤ D*p := by
  obtain ⟨k,hk⟩ := dv
  rw [mul_comm] at hk
  rw [hk,← Nat.succ_mul] at lt
  rw [hk]
  exact Nat.mul_le_mul_right p (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right lt))

lemma late (ha : LexLeast a) (large : 6 < p) (dv : p ∣ a i) : 4 ≤ i := by
  by_contra! h
  exact large.not_ge ((Nat.le_of_dvd (ha.1.2.1 i) dv).trans (initial ha h))

/-- Induct on the end time, allowing the prime to change. -/
lemma noPair (ha : LexLeast a) (hb : 6 ≤ B) (hd : 0 < D)
    (core : ∀ p > B, Nat.Prime p → ∀ i j : ℕ, i < j → j ≤ i+3 →
      i%4 ≠ 0 → j%4 ≠ 0 → p ∣ a i → a j ≤ D*p →
      (p ∣ a j ∨ ∀ k < j, j ≤ k+3 → k%4 ≠ 0 → p ∣ a k) → a i < a j + p)
    (mixed : ∀ p > B, Nat.Prime p → ∀ S : Finset ℕ,
      (∀ q ∈ S, Nat.Prime q ∧ p < q ∧ q ≤ 2*p ∧
        ∃ i j, i < j ∧ j ≤ i+3 ∧ (i%4 = 0 ∨ j%4 = 0) ∧
          ((p ∣ a i ∧ q ∣ a j ∧ a j ≤ D*q) ∨
           (q ∣ a i ∧ p ∣ a j ∧ a j ≤ D*p))) → S.card ≤ Nat.sqrt p)
    (supply : ∀ p > B, Nat.Prime p → ∃ S : Finset ℕ, Nat.sqrt p + 3 < S.card ∧
      ∀ q ∈ S, Nat.Prime q ∧ p < q ∧ D*q < (D+1)*p)
    (j : ℕ) : ∀ p > B, Nat.Prime p → ∀ i < j, j ≤ i+3 →
      p ∣ a i → p ∣ a j → a j ≤ D*p → False := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro p pb hp i ij near pi pj small
    obtain ⟨ci,cj⟩ := corePair ha hp ij near pi pj
    have lo := late ha (hb.trans_lt pb) pj
    have rise := core p pb hp i j ij near ci cj pi small (.inl pj)
    obtain ⟨c,eq⟩ := pi
    obtain ⟨b,ej⟩ := pj
    rw [mul_comm] at eq ej
    have pc : 0 < c := by
      by_contra! le
      have pos := ha.1.2.1 i
      simp [eq,Nat.eq_zero_of_le_zero le] at pos
    have bD := Nat.le_of_mul_le_mul_right (ej.ge.trans small) hp.pos
    have cb : c < b := by
      rw [eq,ej,← Nat.succ_mul] at rise
      have cl := Nat.lt_of_mul_lt_mul_right rise
      have ne : c ≠ b := fun h => ij.ne (ha.1.1 (eq.trans ((congrArg (· * p) h).trans ej.symm)))
      omega
    have only (r : ℕ) (rj : r < j) (jr : j ≤ r+3) (ri : r ≠ i) (dr : p ∣ a r) : False := by
      have di : p ∣ a i := eq.symm ▸ dvd_mul_left _ _
      have dj : p ∣ a j := ej.symm ▸ dvd_mul_left _ _
      rcases lt_or_gt_of_ne ri with h|h
      · exact ih i ij p pb hp r h (by omega) dr di
          (eq.le.trans (Nat.mul_le_mul_right p (cb.le.trans bD)))
      have cr := (corePair ha hp rj jr dr dj).1
      have rlt := core p pb hp r j rj jr cr cj dr small (.inl dj)
      exact ih r rj p pb hp i h (by omega) di dr
        (coeff dr (rlt.trans_le (Nat.add_le_add_right small _)))
    obtain ⟨S,big,hS⟩ := supply p pb hp
    classical
    let W := fun q => ∃ t < j, j ≤ t+3 ∧ a t = c*q
    have few := recent (j := j) a (S.filter W) pc (fun _ h => (mem_filter.mp h).2)
    have many : Nat.sqrt p < (S.filter fun q => ¬ W q).card := by
      have := card_filter_add_card_filter_not (s := S) W
      omega
    apply many.not_ge
    apply mixed p pb hp
    intro q hk
    obtain ⟨hq,out⟩ := mem_filter.mp hk
    obtain ⟨prime,pq,window⟩ := hS q hq
    obtain ⟨cheap,qb⟩ := room hd cb bD pq window
    refine ⟨prime,pq,qb,?_⟩
    by_cases clear : ∀ r < j, j ≤ r+3 → r%4 = 0 → ¬ q ∣ a r
    · obtain ⟨t,tj,et⟩ := consume ha hp prime ij near lo ci cj eq only clear (cheap.trans_eq ej.symm)
      have ti : t < i := by
        by_contra! ge
        exact out ⟨t,tj,by omega,et⟩
      have dt : q ∣ a t := et.symm ▸ dvd_mul_left _ _
      have large := pb.trans pq
      have sm : a t ≤ D*q := et.le.trans (Nat.mul_le_mul_right q (cb.le.trans bD))
      have clean (r : ℕ) (rt : r < t) (tr : t ≤ r+3) (dr : q ∣ a r) : False :=
        ih t tj q large prime r rt tr dr dt sm
      obtain ⟨r,rt,tr,mix,dr⟩ :=
        blocker ha hp prime ti (late ha (hb.trans_lt large) dt) eq et pq clean
      exact ⟨r,t,rt,tr,mix,.inl ⟨dr,dt,sm⟩⟩
    push Not at clear
    obtain ⟨r,rj,jr,iso,dr⟩ := clear
    exact ⟨r,j,rj,jr,.inl iso,.inr ⟨dr,ej.symm ▸ dvd_mul_left _ _,small⟩⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a354717_R1_H2_R2.H2 := by
  intro h1 h2 h3 a ha d
  let D := d+1
  obtain ⟨L,core⟩ := h1 a ha D
  obtain ⟨M,mixed⟩ := h2 a ha D
  obtain ⟨K,supply⟩ := h3 D (Nat.succ_pos d)
  let B := L+M+K+D+7
  refine ⟨B,?_⟩
  intro p pb hp n lo cn slot _
  by_contra! sm
  have small := sm.trans (Nat.mul_le_mul_right p (by omega : d ≤ D))
  have parents : ∃ i j : ℕ, i < j ∧ j < n ∧ n ≤ i+3 ∧ i%4 ≠ 0 ∧ j%4 ≠ 0 := by
    by_cases c : n%4 = 1
    · exact ⟨n-3,n-2,by omega,by omega,by omega,by omega,by omega⟩
    by_cases e : n%4 = 2
    · exact ⟨n-3,n-1,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨n-2,n-1,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨i,j,ij,jn,near,ci,cj⟩ := parents
  have dj := slot j jn (by omega) cj
  have rlt := core p (by omega) hp j n jn (by omega) cj cn dj small (.inr slot)
  exact noPair (B := B) (D := D) ha (by omega) (Nat.succ_pos d)
    (fun q h => core q (by omega)) (fun q h => mixed q (by omega))
    (fun q h => supply q (by omega)) j p pb hp i ij (by omega)
    (slot i (ij.trans jn) near ci) dj (coeff dj (rlt.trans_le (Nat.add_le_add_right small _)))

end OMA.R_oeis_a354717_R1_H2_R2_H2_R1
