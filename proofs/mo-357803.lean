import OMAStatements.S_mo_357803
import Mathlib


/-!
# A test with two successive limits for MO 357803

* bean bounds the gap in a finite losing position by counting replies.
* extend_match propagates a repeated finite window by well-founded
  induction. cap_bound uses the first repetition to bound the least
  winning truncation when just two columns are infinite.
* Rated restricts only the moves at multiplicities four and three.
  The rates lemmas give successive eventual agreement with the game.
  sieve_iff proves that each such test is a finite computation.
* Starting at transpose, an independent argument checks the example
  by simultaneous induction on finite families. The base positions
  have a reply certificate verified in the kernel.
* diagonal_obstruction explains why the order of limits matters here.
  Equal cutoffs give the wrong answer at every value at least three.
  Two extra levels for the inner cutoff give the right one.
* identify and other_board assemble the answer for labeled boards.

References include Huddleston and Shurman, Transfinite Chomp, in
More Games of No Chance, MSRI Publications 42 (2002), sections 5 and 12.
Thomas reported a proof of the example in the source question.
-/

namespace OMA.S_mo_357803
noncomputable def cap (h : Board) (n : ℕ) : Board := bite h 0 n
lemma lost_iff (h : Board) : Lost h ↔ ∀ i k, Safe h i k → ¬Lost (bite h i k) := by
  unfold Lost
  rw [WellFounded.fix_eq]
/- The height bound is inspired by Huddleston and Shurman,
Transfinite Chomp, Theorem 5.1 and Corollary 5.2. Here we count
distinct replies to global truncations, even for arbitrary height arrays. -/
lemma bean (h : Board) (hh : ∀ i : Sq, i ≠ 0 → h i ≠ ⊤)
    (h0 : (((1 + ∑ i ∈ Finset.univ.erase (0 : Sq), (h i).toNat) : ℕ) : ℕ∞) < h 0) :
    ¬ Lost h := by
  classical
  intro hl
  let C := Finset.univ.erase (0 : Sq)
  let D := C.sigma (fun i => Finset.range (h i).toNat)
  let N := 1 + ∑ i ∈ C, (h i).toNat
  have hN : (N : ℕ∞) < h 0 := h0
  have hbot (j : Sq) : (0 : Sq) ≤ j := bot_le
  have hm (n : Fin N) : ((n.val + 1 : ℕ) : ℕ∞) < h 0 :=
    lt_of_le_of_lt (ENat.natCast_le_natCast.mpr n.isLt) hN
  -- Every positive truncation below the origin must have a winning reply.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mo-513120.R1.lean#L23-L37 (via LTS Wiki)
  have replies (n : Fin N) : ∃ x : D,
      Lost (bite (cap h (n.val + 1)) x.val.1 x.val.2) := by
    have hw : ¬Lost (cap h (n.val + 1)) :=
      (lost_iff h).mp hl 0 _ ⟨hm n, Or.inr (Nat.succ_ne_zero _)⟩
    rw [lost_iff] at hw
    push Not at hw
    obtain ⟨i, k, hs, hk⟩ := hw
    have hk' : (k : ℕ∞) < min (h i) ((n.val + 1 : ℕ) : ℕ∞) := by
      simpa only [cap, bite, if_pos (hbot i)] using hs.1
    obtain ⟨hki, hkn⟩ := lt_min_iff.mp hk'
    have hi : i ≠ 0 := by
      intro hi
      subst i
      have he : bite (cap h (n.val + 1)) 0 k = bite h 0 k := by
        funext j
        simp only [cap, bite, if_pos (hbot j), min_assoc, min_eq_right hkn.le]
      rw [he] at hk
      exact (lost_iff h).mp hl 0 k ⟨hki, hs.2⟩ hk
    have hki' : k < (h i).toNat := ENat.natCast_lt_natCast.mp (by
      rw [ENat.natCast_toNat (hh i hi)]
      exact hki)
    exact ⟨⟨⟨i, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr
      ⟨hi, Finset.mem_univ _⟩, Finset.mem_range.mpr hki'⟩⟩, hk⟩
  choose f hf using replies
  -- The larger result still allows the smaller truncation at the origin.
  have distinct (m n : Fin N) (hmn : m < n) : f m ≠ f n := by
    intro he
    have hlm := hf m
    rw [he] at hlm
    let i := (f n).val.1
    let k := (f n).val.2
    have hi : i ≠ 0 := (Finset.mem_erase.mp
      (Finset.mem_sigma.mp (f n).property).1).1
    have hni : ¬i ≤ 0 := fun hle => hi (le_antisymm hle (hbot i))
    have hlt : ((m.val + 1 : ℕ) : ℕ∞) < ((n.val + 1 : ℕ) : ℕ∞) :=
      ENat.natCast_lt_natCast.mpr (Nat.succ_lt_succ hmn)
    have hs : Safe (bite (cap h (n.val + 1)) i k) 0 (m.val + 1) := by
      refine ⟨?_, Or.inr (Nat.succ_ne_zero _)⟩
      simp only [cap, bite, if_neg hni, if_pos (hbot 0), min_eq_right (hm n).le]
      exact hlt
    have heq : bite (bite (cap h (n.val + 1)) i k) 0 (m.val + 1) =
        bite (cap h (m.val + 1)) i k := by
      funext j
      simp only [cap, bite, if_pos (hbot j)]
      by_cases hj : i ≤ j
      · rw [if_pos hj, if_pos hj, min_right_comm _ (k : ℕ∞), min_assoc (h j),
          min_eq_right hlt.le]
      · rw [if_neg hj, if_neg hj, min_assoc, min_eq_right hlt.le]
    apply (lost_iff _).mp (hf n) 0 (m.val + 1) hs
    exact heq.symm ▸ hlm
  have hinj : Function.Injective f := by
    intro m n he
    exact le_antisymm (le_of_not_gt (fun hlt => distinct n m hlt he.symm))
      (le_of_not_gt (fun hlt => distinct m n hlt he))
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  simp only [N, D, Finset.card_sigma, Finset.card_range] at hcard
  omega


abbrev Fringe (B : ℕ) := Sq → Fin (B+1)

def slab {B : ℕ} (e : Sq) (f : Fringe B) (a b : ℕ) : Board := fun i =>
  if i = 0 then a else if i = e then b else (f i).val

def trim {B : ℕ} (f : Fringe B) (i : Sq) (k : ℕ) : Fringe B :=
  fun j => if i ≤ j then ⟨min (f j).val k, lt_of_le_of_lt (min_le_left _ _) (f j).isLt⟩
    else f j

def seen {B : ℕ} (e : Sq) (f : Fringe B) (s : ℕ) : Prop :=
  ∃ n, 0 < n ∧ n < s ∧ Lost (cap (slab e f s s) n)

def Match (B : ℕ) (e : Sq) (s t : ℕ) : Prop :=
  (∀ f : Fringe B, seen e f s ↔ seen e f t) ∧
  ∀ (f : Fringe B) (u v : ℕ), u ≤ width B → v ≤ width B →
    (Lost (slab e f (s+u) (s+v)) ↔ Lost (slab e f (t+u) (t+v)))

lemma gap {B : ℕ} {e : Sq} (he : e ≠ 0) (f : Fringe B) (u v : ℕ)
    (hu : v + width B < u) : ¬Lost (slab e f u v) := by
  apply bean
  · intro i hi
    simp only [slab, if_neg hi]
    split <;> simp
  · let C := Finset.univ.erase (0 : Sq)
    have hC : e ∈ C := Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩
    have hc : (C.erase e).card ≤ 9 :=
      Finset.card_erase_le.trans (show C.card ≤ 9 by decide)
    have hsum : (∑ i ∈ C.erase e, (slab e f u v i).toNat) ≤ 9 * B := by
      calc
        _ ≤ ∑ _i ∈ C.erase e, B := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
          have hi0 := (Finset.mem_erase.mp hmem).1
          simpa only [slab, if_neg hi0, if_neg hne, ENat.toNat_natCast] using
            (Nat.le_of_lt_succ (f i).isLt)
        _ = (C.erase e).card * B := by simp
        _ ≤ 9 * B := Nat.mul_le_mul_right B hc
    have hz : slab e f u v 0 = (u : ℕ∞) := by simp [slab]
    have hv : (slab e f u v e).toNat = v := by simp [slab, he]
    rw [hz, ENat.natCast_lt_natCast, ← Finset.add_sum_erase C _ hC, hv]
    unfold width at hu
    omega

lemma short_cut {B : ℕ} {e : Sq} (he : e ≠ 0) (f : Fringe B) (s u v : ℕ)
    (hu : width B < u) (i : Sq) (hi : i ≠ 0) (hie : i ≤ e)
    (k : ℕ) (hk : k < s) : ¬Lost (bite (slab e f (s+u) (s+v)) i k) := by
  have hi0 : ¬ i ≤ 0 := fun h => hi (le_antisymm h bot_le)
  have hke : (k : ℕ∞) ≤ ((s+v : ℕ) : ℕ∞) := ENat.natCast_le_natCast.mpr (by omega)
  have hcast : Monotone (fun m : ℕ => (m : ℕ∞)) :=
    fun _ _ h => ENat.natCast_le_natCast.mpr h
  have hb : bite (slab e f (s+u) (s+v)) i k = slab e (trim f i k) (s+u) k := by
    funext j
    by_cases hj0 : j = 0
    · subst j
      simp [bite, hi0, slab]
    by_cases hje : j = e
    · subst j
      simp only [bite, if_pos hie, slab, if_neg he, if_true, min_eq_right hke]
    by_cases hij : i ≤ j
    · simp only [bite, slab, trim, if_pos hij, if_neg hj0, if_neg hje]
      exact hcast.map_min.symm
    · simp only [bite, slab, trim, if_neg hij, if_neg hj0, if_neg hje]
  rw [hb]
  exact gap he (trim f i k) (s+u) k (by omega)
lemma bite_lt {h : Board} {i : Sq} {k : ℕ} (s : Safe h i k) : bite h i k < h :=
  Pi.lt_def.mpr ⟨fun j => by unfold bite; split <;> simp,
    i, by simpa only [bite, le_refl, if_true] using min_lt_of_right_lt s.1⟩

lemma level_cap {B : ℕ} (e : Sq) (f : Fringe B) (s u v k : ℕ) (hk : k < s) :
    cap (slab e f (s+u) (s+v)) k = cap (slab e f s s) k := by
  funext j
  have h : (0 : Sq) ≤ j := bot_le
  simp only [cap, bite, if_pos h, slab]
  split_ifs
  · rw [min_eq_right (ENat.natCast_le_natCast.mpr (by omega)), min_eq_right (ENat.natCast_le_natCast.mpr hk.le)]
  · rw [min_eq_right (ENat.natCast_le_natCast.mpr (by omega)), min_eq_right (ENat.natCast_le_natCast.mpr hk.le)]
  · rfl

/-- The same offsets give a legal move at every possible window location. -/
def Next {B : ℕ} (e : Sq) (f g : Fringe B) (u v a b : ℕ) : Prop :=
  ∀ r : ℕ, B < r → ∃ i k, Safe (slab e f (r+u) (r+v)) i k ∧
    bite (slab e f (r+u) (r+v)) i k = slab e g (r+a) (r+b)

lemma level_iff {B : ℕ} {e : Sq} {s : ℕ} (he : e ≠ 0) (hs : B < s)
    (f : Fringe B) (u v : ℕ) (hu : width B < u) (hv : v ≤ u) :
    ¬Lost (slab e f (s+u) (s+v)) ↔ seen e f s ∨
      ∃ (g : Fringe B) (a b : ℕ), b ≤ a ∧ Next e f g u v a b ∧
        Lost (slab e g (s+a) (s+b)) := by
  have bot (j : Sq) : (0 : Sq) ≤ j := bot_le
  have high (j : Sq) (r : ℕ) (hr : B < r) (d : ℕ) :
      ((f j).val : ℕ∞) ≤ ((r+d : ℕ) : ℕ∞) :=
    ENat.natCast_le_natCast.mpr (by have := (f j).isLt; omega)
  constructor
  · intro hn
    rw [lost_iff] at hn
    push Not at hn
    obtain ⟨i,k,hl,hp⟩ := hn
    by_cases hi : i = 0
    · subst i
      by_cases hk : k < s
      · left
        exact ⟨k, Nat.pos_of_ne_zero (hl.2.resolve_left (not_not.mpr rfl)), hk,
          level_cap e f s u v k hk ▸ (show Lost (cap (slab e f (s+u) (s+v)) k) from hp)⟩
      have hk' : k < s+u := by simpa [slab, -Nat.cast_add] using hl.1
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hk)
      have eq (r : ℕ) (hr : B < r) : bite (slab e f (r+u) (r+v)) 0 (r+a) =
          slab e f (r+a) (r+min v a) := by
        funext j
        simp only [bite, if_pos (bot j), slab]
        split_ifs
        · exact min_eq_right (ENat.natCast_le_natCast.mpr (by omega))
        · rcases le_total v a with h|h
          · rw [min_eq_left h, min_eq_left (ENat.natCast_le_natCast.mpr (by omega))]
          · rw [min_eq_right h, min_eq_right (ENat.natCast_le_natCast.mpr (by omega))]
        · exact min_eq_left (high j r hr a)
      right
      refine ⟨f, a, min v a, min_le_right _ _, ?_, (eq s hs) ▸ hp⟩
      intro r hr
      exact ⟨0, r+a, ⟨by simpa [slab, -Nat.cast_add] using (by omega : r+a < r+u), Or.inr (by omega)⟩,
        eq r hr⟩
    by_cases hie : i ≤ e
    · have hk : s ≤ k := le_of_not_gt (fun h => short_cut he f s u v hu i hi hie k h hp)
      have ie : i = e := by
        by_contra h
        have : k < (f i).val := by simpa [slab, hi, h] using hl.1
        have := (f i).isLt
        omega
      subst i
      have hk' : k < s+v := by simpa [slab, he, -Nat.cast_add] using hl.1
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
      have eq (r : ℕ) (hr : B < r) : bite (slab e f (r+u) (r+v)) e (r+a) =
          slab e f (r+u) (r+a) := by
        funext j
        by_cases hj : j = 0
        · subst j
          simp [bite, slab, show ¬e ≤ 0 from fun h => he (le_antisymm h (bot _))]
        by_cases hj' : j = e
        · subst j
          simp only [bite, slab, if_neg he, le_refl, if_true]
          exact min_eq_right (ENat.natCast_le_natCast.mpr (by omega))
        simp [bite, slab, hj, hj', -Nat.cast_add, min_eq_left (high j r hr a)]
      right
      refine ⟨f,u,a,by omega,?_,(eq s hs) ▸ hp⟩
      intro r hr
      exact ⟨e,r+a,⟨by simpa [slab, he, -Nat.cast_add] using (by omega : r+a < r+v), Or.inl he⟩,eq r hr⟩
    have ine : i ≠ e := fun h => hie h.le
    have hk : k < (f i).val := by simpa [slab, hi, ine] using hl.1
    have eq (r : ℕ) : bite (slab e f (r+u) (r+v)) i k =
        slab e (trim f i k) (r+u) (r+v) := by
      funext j
      by_cases hj : j = 0
      · subst j
        simp [bite, slab, show ¬i ≤ 0 from fun h => hi (le_antisymm h (bot _))]
      by_cases hj' : j = e
      · subst j
        simp [bite, slab, hie]
      simp only [bite, slab, trim, if_neg hj, if_neg hj']
      split_ifs
      · have mono : Monotone (fun n : ℕ => (n : ℕ∞)) := fun _ _ h => ENat.natCast_le_natCast.mpr h
        exact mono.map_min.symm
      · rfl
    right
    refine ⟨trim f i k,u,v,hv,?_,(eq s) ▸ hp⟩
    exact fun r _ => ⟨i,k,⟨by simpa [slab, hi, ine] using hk, Or.inl hi⟩,eq r⟩
  · rintro (⟨k,hk,ks,hl⟩|⟨g,a,b,_,nxt,hl⟩) hp
    · rw [← level_cap e f s u v k ks] at hl
      exact (lost_iff _).mp hp 0 k
        ⟨by simpa [slab, -Nat.cast_add] using (by omega : k < s+u), Or.inr hk.ne'⟩ hl
    obtain ⟨i,k,l,h⟩ := nxt s hs
    exact (lost_iff _).mp hp i k l (h.symm ▸ hl)

lemma extend_match {B : ℕ} {e : Sq} {s t : ℕ} (he : e ≠ 0) (hs : B < s) (ht : B < t)
    (m : Match B e s t) (f : Fringe B) (u v : ℕ) (hv : v ≤ u) :
    Lost (slab e f (s+u) (s+v)) ↔ Lost (slab e f (t+u) (t+v)) := by
  generalize ha : slab e f (s+u) (s+v) = H
  induction H using WellFoundedLT.induction generalizing u v f with
  | ind H ih =>
    subst H
    by_cases hu : u ≤ width B
    · exact m.2 _ _ _ hu (hv.trans hu)
    rw [← not_iff_not, level_iff he hs f u v (lt_of_not_ge hu) hv,
      level_iff he ht f u v (lt_of_not_ge hu) hv, m.1 f]
    apply or_congr Iff.rfl
    apply exists_congr
    intro g
    apply exists_congr
    intro a
    apply exists_congr
    intro b
    apply and_congr_right
    intro h
    apply and_congr_right
    intro nxt
    obtain ⟨i,k,l,r⟩ := nxt s hs
    have op := ih _ (bite_lt l) g a b h r.symm
    rw [r] at op
    exact op
lemma match_exists (B : ℕ) (e : Sq) :
    ∃ s t : ℕ, B < s ∧ s < t ∧ t < bound B ∧ Match B e s t := by
  classical
  let W := Fin (width B + 1)
  let Key := Fringe B × (Unit ⊕ (W × W))
  let N := Fintype.card (Key → Bool)
  let sig (s : ℕ) : Key → Bool := fun x => match x.2 with
    | .inl _ => decide (seen e x.1 s)
    | .inr p => decide (Lost (slab e x.1 (s+p.1.val) (s+p.2.val)))
  have hc : bound B = B + 2 + N := by
    simp only [N, Key, W, Fringe, Sq, Fintype.card_fun, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_unit, bound, pow_two]
  have pair : ∃ i j : Fin (N+1), i < j ∧ sig (B+1+i.val) = sig (B+1+j.val) := by
    obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (N+1) => sig (B+1+i.val)) (by rw [Fintype.card_fin]; exact Nat.lt_succ_self N)
    rcases lt_or_gt_of_ne hij with hi | hi
    · exact ⟨i, j, hi, h⟩
    · exact ⟨j, i, hi, h.symm⟩
  obtain ⟨i, j, hij, h⟩ := pair
  refine ⟨B+1+i.val, B+1+j.val, by omega, by omega, by omega, ?_, ?_⟩
  · intro f
    exact decide_eq_decide.mp (congrFun h (f, .inl ()))
  · intro f u v hu hv
    exact decide_eq_decide.mp (congrFun h (f, .inr (⟨u, Nat.lt_succ_of_le hu⟩,
      ⟨v, Nat.lt_succ_of_le hv⟩)))

lemma cap_bound (h : Board) (e : Sq) (he : e ≠ 0) (h0 : h 0 = ⊤) (ht : h e = ⊤)
    (B : ℕ) (hh : ∀ i, i ≠ 0 → i ≠ e → h i ≤ (B : ℕ∞))
    (w : ∃ n : ℕ, 0 < n ∧ Lost (cap h n)) :
    ∃ n : ℕ, 0 < n ∧ n < bound B ∧ Lost (cap h n) := by
  classical
  let f : Fringe B := fun i => ⟨min (h i).toNat B, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have eq (n : ℕ) (hn : B < n) : cap h n = slab e f n n := by
    funext i
    have hbot : (0 : Sq) ≤ i := bot_le
    simp only [cap, bite, if_pos hbot, slab]
    by_cases hi : i = 0
    · simp [hi, h0]
    by_cases hj : i = e
    · simp [hj, he, ht]
    have hb := hh i hi hj
    have hnf := ENat.toNat_le_toNat hb (ENat.natCast_lt_top _).ne
    rw [ENat.toNat_natCast] at hnf
    have hne := (hb.trans_lt (ENat.natCast_lt_top _)).ne
    simp only [if_neg hi, if_neg hj, f, min_eq_left hnf, ENat.natCast_toNat hne,
      min_eq_left (hb.trans (ENat.natCast_le_natCast.mpr hn.le))]
  obtain ⟨s, t, hs, hst, hb, hm⟩ := match_exists B e
  let n := Nat.find w
  have hw : 0 < n ∧ Lost (cap h n) := Nat.find_spec w
  refine ⟨n, hw.1, ?_, hw.2⟩
  by_contra! hn
  have hl : Lost (slab e f (t+(n-t)) (t+(n-t))) := by
    rw [Nat.add_sub_of_le (by omega), ← eq n (by omega)]
    exact hw.2
  have hl' := (extend_match he hs (by omega) hm f (n-t) (n-t) le_rfl).mpr hl
  rw [← eq _ (by omega)] at hl'
  exact Nat.find_min w (show s+(n-t) < n by omega) ⟨by omega, hl'⟩
def allowed (c : ℕ → ℕ∞) (h : Board) (i : Sq) (k : ℕ) : Prop :=
  h i = ⊤ → (k : ℕ∞) < c (tops h).card

def Rated (c : ℕ → ℕ∞) : Board → Prop :=
  (wellFounded_lt (α := Board)).fix fun h rec =>
    ∀ (i : Sq) (k : ℕ) (s : Safe h i k), allowed c h i k → ¬rec (bite h i k)
      (bite_lt s)

lemma rated_iff (c : ℕ → ℕ∞) (h : Board) :
    Rated c h ↔ ∀ i k, Safe h i k → allowed c h i k → ¬Rated c (bite h i k) := by
  unfold Rated
  rw [WellFounded.fix_eq]

def settings (a b : ℕ) (r : ℕ) : ℕ∞ :=
  if r = 4 then a else if r = 3 then b else ⊤
private lemma rates_subset {h : Board} {i : Sq} {k : ℕ} (s : Safe h i k) :
    tops (bite h i k) ⊆ tops h := by
  intro j hj
  have ht := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, top_unique (ht ▸ (bite_lt s).le j)⟩

private lemma rates_drop {h : Board} {i : Sq} {k : ℕ} (s : Safe h i k) (hi : h i = ⊤) :
    (tops (bite h i k)).card < (tops h).card := by
  refine Finset.card_lt_card ⟨rates_subset s, fun hsub => ?_⟩
  have hmem : i ∈ tops h := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hlt : bite h i k i < ⊤ := by
    simp only [bite, le_refl, if_true]
    exact min_lt_of_right_lt (ENat.natCast_lt_top k)
  exact hlt.ne (Finset.mem_filter.mp (hsub hmem)).2

-- One fixed winning reply suffices once safe allowed children have their true outcomes.
private lemma rates_transfer (h : Board) :
    ∃ m : ℕ, ∀ c : ℕ → ℕ∞, (m : ℕ∞) ≤ c (tops h).card →
      (∀ i k, Safe h i k → allowed c h i k → (Rated c (bite h i k) ↔ Lost (bite h i k))) →
      (Rated c h ↔ Lost h) := by
  classical
  by_cases hl : Lost h
  · refine ⟨0, fun c _ children => ⟨fun _ => hl, fun _ => (rated_iff c h).mpr ?_⟩⟩
    intro i k s ha hc
    exact (lost_iff h).mp hl i k s ((children i k s ha).mp hc)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mo-513120.R1.lean#L23-L37 (via LTS Wiki)
  have hw := hl
  rw [lost_iff] at hw
  push Not at hw
  obtain ⟨i, k, s, hk⟩ := hw
  refine ⟨k+1, fun c hm children => ⟨fun hr => ?_, fun h' => (hl h').elim⟩⟩
  have ha : allowed c h i k := fun _ =>
    (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k)).trans_le hm
  exact ((rated_iff c h).mp hr i k s ha ((children i k s ha).mpr hk)).elim

lemma rates_two (h : Board) (hh : (tops h).card ≤ 2) (a b : ℕ) :
    Rated (settings a b) h ↔ Lost h := by
  induction h using WellFoundedLT.induction with
  | ind h ih =>
    obtain ⟨m, hm⟩ := rates_transfer h
    apply hm
    · simp [settings, show (tops h).card ≠ 4 by omega, show (tops h).card ≠ 3 by omega]
    · exact fun i k s _ => ih _ (bite_lt s) ((Finset.card_le_card (rates_subset s)).trans hh)

open Filter in
lemma rates_three (h : Board) (hh : (tops h).card ≤ 3) (a : ℕ) :
    ∀ᶠ b : ℕ in atTop, (Rated (settings a b) h ↔ Lost h) := by
  induction h using WellFoundedLT.induction with
  | ind h ih =>
    have finite : ∀ᶠ b : ℕ in atTop, ∀ (i : Sq) (k : Fin (h i).toNat),
        Safe h i k.val → (Rated (settings a b) (bite h i k.val) ↔ Lost (bite h i k.val)) := by
      simp only [Filter.eventually_all]
      intro i k s
      exact ih _ (bite_lt s) ((Finset.card_le_card (rates_subset s)).trans hh)
    obtain ⟨m, hm⟩ := rates_transfer h
    filter_upwards [finite, eventually_ge_atTop m] with b hb hmb
    apply hm
    · simp [settings, show (tops h).card ≠ 4 by omega]
      split <;> simp [hmb]
    · intro i k s _
      by_cases hi : h i = ⊤
      · exact rates_two _ (by have := rates_drop s hi; omega) a b
      · have hk := ENat.natCast_lt_natCast.mp
          (show (k : ℕ∞) < ((h i).toNat : ℕ∞) by rw [ENat.natCast_toNat hi]; exact s.1)
        exact hb i ⟨k, hk⟩ s

open Filter in
lemma rates (h : Board) (hh : (tops h).card ≤ 4) :
    ∀ᶠ a : ℕ in atTop, ∀ᶠ b : ℕ in atTop, (Rated (settings a b) h ↔ Lost h) := by
  induction h using WellFoundedLT.induction with
  | ind h ih =>
    by_cases h3 : (tops h).card ≤ 3
    · exact Eventually.of_forall fun a => rates_three h h3 a
    have h4 : (tops h).card = 4 := by omega
    have finite : ∀ᶠ a : ℕ in atTop, ∀ᶠ b : ℕ in atTop, ∀ (i : Sq) (k : Fin (h i).toNat),
        Safe h i k.val → (Rated (settings a b) (bite h i k.val) ↔ Lost (bite h i k.val)) := by
      simp only [Filter.eventually_all]
      intro i k s
      exact ih _ (bite_lt s) ((Finset.card_le_card (rates_subset s)).trans hh)
    obtain ⟨m, hm⟩ := rates_transfer h
    filter_upwards [finite, eventually_ge_atTop m] with a ha hma
    -- With a fixed, only finitely many top bites have to agree as b varies.
    have top : ∀ᶠ b : ℕ in atTop, ∀ (i : Sq) (k : Fin a), h i = ⊤ → Safe h i k.val →
        (Rated (settings a b) (bite h i k.val) ↔ Lost (bite h i k.val)) := by
      simp only [Filter.eventually_all]
      intro i k hi s
      have drop := rates_drop s hi
      exact rates_three (bite h i k.val) (by omega) a
    filter_upwards [ha, top] with b hb ht
    apply hm
    · simp [settings, h4, hma]
    · intro i k s hallow
      by_cases hi : h i = ⊤
      · have hk : k < a := by simpa [settings, h4] using hallow hi
        exact ht i ⟨k, hk⟩ hi s
      · have hk := ENat.natCast_lt_natCast.mp
          (show (k : ℕ∞) < ((h i).toNat : ℕ∞) by rw [ENat.natCast_toNat hi]; exact s.1)
        exact hb i ⟨k, hk⟩ s
-- These three verification steps adapt the finite Chomp checker to infinite heights.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/proofs/mo-229225.lean#L96-L99 (via LTS Wiki)
lemma crop_eq (h : Board) (i : Sq) (k : ℕ) : crop h i k = bite h i k := by
  funext j
  by_cases hij : i ≤ j
  · simp only [crop, bite, if_pos hij]
    by_cases ht : h j = ⊤
    · simp [ht]
    have hcast : Monotone (fun m : ℕ => (m : ℕ∞)) :=
      fun _ _ h => ENat.natCast_le_natCast.mpr h
    rw [if_neg ht, hcast.map_min, ENat.natCast_toNat ht]
  · simp [crop, bite, hij]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/proofs/mo-229225.lean#L109-L112 (via LTS Wiki)
lemma score_lt {M : ℕ} {h : Board} {i : Sq} {k : ℕ}
    (s : Safe h i k) (hk : k < M) : score M (bite h i k) < score M h := by
  rw [← crop_eq]
  unfold score
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hij : i ≤ j
    · by_cases ht : h j = ⊤
      · simpa [crop, hij, ht] using hk.le
      · simp [crop, hij, ht]
    · simp [crop, hij]
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    by_cases ht : h i = ⊤
    · simpa [crop, ht] using hk
    have hki : k < (h i).toNat := ENat.natCast_lt_natCast.mp (by
      rw [ENat.natCast_toNat ht]
      exact s.1)
    simpa [crop, ht, min_eq_right hki.le] using hki

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/proofs/mo-229225.lean#L63-L83 (via LTS Wiki)
lemma scan_iff (a b M n : ℕ) (h : Board) :
    scan a b M (n+1) h = true ↔ (tops h).card ≠ 1 ∧
      ∀ i k, k < movesN a b M h i → (i ≠ 0 ∨ k ≠ 0) →
        scan a b M n (bite h i k) ≠ true := by
  rw [scan]
  by_cases ht : (tops h).card = 1
  · simp [ht]
  rw [if_neg ht, and_iff_right ht]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', crop_eq]
  constructor
  · rintro ha ⟨x, y⟩ k hk hsafe
    have hz := ha x (List.mem_finRange x) y (List.mem_finRange y) k hk
    grind
  · intro ha x _ y _ k hk
    have hz := ha (x, y) k hk
    grind
lemma bite_anti {h : Board} (hm : Antitone h) (i : Sq) (k : ℕ) :
    Antitone (bite h i k) := by
  intro x y hxy
  by_cases hx : i ≤ x
  · simp only [bite, if_pos hx, if_pos (hx.trans hxy)]
    exact min_le_min (hm hxy) le_rfl
  · simp only [bite, if_neg hx]
    split
    · exact (min_le_left _ _).trans (hm hxy)
    · exact hm hxy

lemma single_top {h : Board} (hm : Antitone h) (hc : (tops h).card = 1) : ¬Lost h := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc
  have iff (i : Sq) : h i = ⊤ ↔ i = e := by
    have hmem : h i = ⊤ ↔ i ∈ tops h := by simp [tops]
    rw [hmem, he, Finset.mem_singleton]
  have h0 : h 0 = ⊤ := top_unique (((iff e).mpr rfl) ▸ hm (show (0:Sq) ≤ e from bot_le))
  have zero := (iff 0).mp h0
  exact bean h (fun i hi t => hi (((iff i).mp t).trans zero.symm))
    (by rw [h0]; exact ENat.natCast_lt_top _)

lemma pair_cut {h : Board} (hm : Antitone h) (hc : (tops h).card = 2)
    {B : ℕ} (hb : ∀ i, (h i).toNat ≤ B)
    {i : Sq} {k : ℕ} (s : Safe h i k) (ht : h i = ⊤) (hp : Lost (bite h i k)) :
    ∃ n : ℕ, 0 < n ∧ n < bound B ∧ Lost (cap h n) := by
  have h0 : h 0 = ⊤ := top_unique (ht ▸ hm (show (0:Sq) ≤ i from bot_le))
  have hz : i = 0 := by
    by_contra hi
    have h1 : (bite h i k) 0 = ⊤ := by
      rw [bite, if_neg (fun he => hi (le_antisymm he bot_le)), h0]
    have gt := Finset.card_pos.mpr
      (show (tops (bite h i k)).Nonempty from
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)
    have lt := rates_drop s ht
    exact single_top (bite_anti hm i k) (by omega) hp
  subst i
  obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp hc
  have mem (j : Sq) : h j = ⊤ ↔ j = x ∨ j = y := by
    have e : h j = ⊤ ↔ j ∈ tops h := by simp [tops]
    simp only [e, he, Finset.mem_insert, Finset.mem_singleton]
  have pair : ∃ e : Sq, e ≠ 0 ∧ h e = ⊤ ∧ ∀ j, j ≠ 0 → j ≠ e → h j ≠ ⊤ := by
    rcases (mem 0).mp h0 with hp'|hp'
    · subst x
      exact ⟨y,hxy.symm,(mem _).mpr (.inr rfl), fun j hj hj' h' => ((mem j).mp h').elim hj hj'⟩
    · subst y
      exact ⟨x,hxy,(mem _).mpr (.inl rfl), fun j hj hj' h' => ((mem j).mp h').elim hj' hj⟩
  obtain ⟨e, hne, t, rest⟩ := pair
  apply cap_bound h e hne h0 t B _ ⟨k, Nat.pos_of_ne_zero (s.2.resolve_left (not_not.mpr rfl)), hp⟩
  intro j h1 h2
  simpa only [ENat.natCast_toNat (rest j h1 h2)] using ENat.natCast_le_natCast.mpr (hb j)

lemma move_iff {a b M : ℕ} {h : Board} (ha : a < M) (hb : b < M)
    (pool : ∀ i, (h i).toNat < M) (i : Sq) (k : ℕ) :
    k < movesN a b M h i ↔ k < M ∧ (k:ℕ∞) < h i ∧ allowed (settings a b) h i k := by
  by_cases hi : h i = ⊤
  · simp only [movesN, hi, ENat.natCast_lt_top, allowed, settings,
      true_implies, true_and]
    split_ifs <;> simp only [ENat.natCast_lt_natCast, ENat.natCast_lt_top, and_true] <;> omega
  have hn : (k:ℕ∞) < h i ↔ k < (h i).toNat := by
    rw [← ENat.natCast_lt_natCast, ENat.natCast_toNat hi]
  simp only [movesN, allowed, hi, false_implies, hn, and_true]
  exact ⟨fun hk => ⟨hk.trans (pool _),hk⟩,And.right⟩

lemma scan_rate {a b B M : ℕ} (ha : a ≤ B) (hb : b ≤ B) (hM : B < M) (eM : M = bound B)
    (n : ℕ) (h : Board) (hm : Antitone h) (hc : (tops h).card ≤ 4)
    (pool : ∀ i, (h i).toNat < M) (small : 2 ≤ (tops h).card → ∀ i, (h i).toNat ≤ B)
    (fuel : score M h < n) : scan a b M n h = true ↔ Rated (settings a b) h := by
  induction n generalizing h with
  | zero => omega
  | succ n ih =>
    rw [scan_iff]
    by_cases ho : (tops h).card = 1
    · rw [rates_two h (by omega)]
      simp [ho, single_top hm ho]
    rw [and_iff_right ho]
    have step := move_iff (ha.trans_lt hM) (hb.trans_lt hM) pool
    have child (i : Sq) (k : ℕ) (s : Safe h i k) (u : allowed (settings a b) h i k)
        (hk : k < M) :
        scan a b M n (bite h i k) = true ↔ Rated (settings a b) (bite h i k) := by
      have le := Finset.card_le_card (rates_subset s)
      refine ih _ (bite_anti hm i k) (le.trans hc) ?_ ?_ (by have := score_lt s hk; omega)
      · intro j
        rw [← crop_eq]
        unfold crop
        split_ifs <;> (try simp only [ENat.toNat_natCast]) <;> have := pool j <;> omega
      · intro h2 j
        have parent := small (h2.trans le)
        have hkb : k ≤ B := by
          by_cases hi : h i = ⊤
          · have drop := rates_drop s hi
            have hk' := u hi
            rcases (show (tops h).card = 4 ∨ (tops h).card = 3 by omega) with c|c <;>
              simp [settings, c] at hk' <;> omega
          · have lt : k < (h i).toNat := ENat.natCast_lt_natCast.mp
              (by rw [ENat.natCast_toNat hi]; exact s.1)
            exact lt.le.trans (parent i)
        rw [← crop_eq]
        unfold crop
        split_ifs <;> (try simp only [ENat.toNat_natCast]) <;> have := parent j <;> omega
    rw [rated_iff]
    constructor
    · intro f i k s u p
      by_cases hk : k < M
      · exact f i k ((step i k).mpr ⟨hk,s.1,u⟩) s.2 ((child i k s u hk).mpr p)
      have hi : h i = ⊤ := by
        by_contra hn
        have := ENat.natCast_lt_natCast.mp
          (show (k : ℕ∞) < ((h i).toNat : ℕ∞) by rw [ENat.natCast_toNat hn]; exact s.1)
        exact hk (this.trans (pool i))
      have h2 : (tops h).card = 2 := by
        have drop := rates_drop s hi
        have h' := u hi
        by_contra hne
        rcases (show (tops h).card = 4 ∨ (tops h).card = 3 by omega) with c|c <;>
          simp [settings, c] at h' <;> omega
      have h0 : h 0 = ⊤ := top_unique (hi ▸ hm (show (0:Sq) ≤ i from bot_le))
      have drop := rates_drop s hi
      have w := (rates_two _ (by omega : (tops (bite h i k)).card ≤ 2) a b).mp p
      obtain ⟨m,hm',hmM,hp⟩ := pair_cut hm h2 (small h2.ge) s hi w
      rw [← eM] at hmM
      have s' : Safe h 0 m := ⟨by rw [h0]; exact ENat.natCast_lt_top _, Or.inr hm'.ne'⟩
      have u' : allowed (settings a b) h 0 m := by simp [allowed,settings,h2]
      have d := rates_drop s' h0
      exact f 0 m ((step 0 m).mpr ⟨hmM,s'.1,u'⟩) s'.2
        ((child 0 m s' u' hmM).mpr
          ((rates_two _ (by omega : (tops (bite h 0 m)).card ≤ 2) a b).mpr hp))
    · intro f i k hl ss p
      obtain ⟨hk,h',u⟩ := (step i k).mp hl
      exact f i k ⟨h',ss⟩ u ((child i k ⟨h',ss⟩ u hk).mp p)

lemma sieve_iff (a b : ℕ) (h : Board) (hm : Antitone h) (hh : (tops h).card ≤ 4) :
    sieve a b h = true ↔ Rated (settings a b) h := by
  let B := ceilingN a b h
  have ha : a ≤ B := (le_max_left a b).trans (le_max_left _ _)
  have hb : b ≤ B := (le_max_right a b).trans (le_max_left _ _)
  have pool (i) : (h i).toNat ≤ B :=
    (Finset.le_sup (f := fun j => (h j).toNat) (Finset.mem_univ i)).trans (le_max_right _ _)
  have lt : B < bound B := (show B < B + 2 by omega).trans_le (Nat.le_add_right _ _)
  exact scan_rate ha hb lt rfl _ _ hm hh (fun i => (pool i).trans_lt lt) (fun _ => pool)
    (Nat.lt_succ_self _)


lemma transpose (h : Board) : Lost (fun i => h i.swap) ↔ Lost h := by
  induction h using WellFoundedLT.induction with
  | ind h ih =>
    have eq (i : Sq) (k : ℕ) : bite (fun j => h j.swap) i.swap k =
        fun j => bite h i k j.swap := by
      funext j
      have comm : i.swap ≤ j ↔ i ≤ j.swap := and_comm
      simp only [bite, comm]
    have safe (i : Sq) (k : ℕ) : Safe (fun j => h j.swap) i.swap k ↔ Safe h i k := by
      have zero : i.swap = (0:Sq) ↔ i = 0 :=
        ⟨fun e => by rw [← Prod.swap_swap i, e]; rfl, fun e => by rw [e]; rfl⟩
      simp only [Safe, Prod.swap_swap, Ne, zero]
    rw [lost_iff, lost_iff h]
    constructor
    · intro hl i k s p
      have w := hl i.swap k ((safe i k).mpr s)
      rw [eq] at w
      exact w ((ih _ (bite_lt s)).mpr p)
    · intro hl i k s p
      have t : Safe h i.swap k := (safe i.swap k).mp (by simpa only [Prod.swap_swap] using s)
      apply hl i.swap k t
      apply (ih _ (bite_lt t)).mp
      rw [← eq, Prod.swap_swap]
      exact p

abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def asBoard (r : Row) : Board :=
  let (u,v,w,z,a,b,c) := r
  fun i => ![![u,v,a],![w,z,b],![c,0,0]] i.1 i.2

def P (r : Row) : Prop := Lost (asBoard r)

def ht (r : Row) (i : Fin 7) : ℕ :=
  let (u,v,w,z,a,b,c) := r
  ![u,v,w,z,a,b,c] i

def cut (r : Row) (i : Fin 7) (k : ℕ) : Row :=
  let (u,v,w,z,a,b,c) := r
  ![(min u k,min v k,min w k,min z k,min a k,min b k,min c k),
    (u,min v k,w,min z k,min a k,min b k,c),
    (u,v,min w k,min z k,a,min b k,min c k),
    (u,v,w,min z k,a,min b k,c),
    (u,v,w,z,min a k,min b k,c),
    (u,v,w,z,a,min b k,c),
    (u,v,w,z,a,b,min c k)] i

def loc (i : Fin 7) : Sq :=
  ![(0,0),(0,1),(1,0),(1,1),(0,2),(1,2),(2,0)] i

lemma loc_height (r : Row) (i : Fin 7) : asBoard r (loc i) = ↑(ht r i) := by
  rcases r with ⟨u,v,w,z,a,b,c⟩
  fin_cases i <;> rfl

lemma loc_safe (r : Row) (i : Fin 7) (k : ℕ) :
    Safe (asBoard r) (loc i) k ↔ k < ht r i ∧ (i ≠ 0 ∨ k ≠ 0) := by
  have z : ∀ j, loc j = 0 ↔ j = 0 := by decide
  simp only [Safe, loc_height, ENat.natCast_lt_natCast, Ne, z i]

-- Coordinate expansion adapted to seven supported columns.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/proofs/mo-229225.lean#L96-L99 (via LTS Wiki)
lemma move_row (r : Row) (i : Fin 7) (k : ℕ) :
    bite (asBoard r) (loc i) k = asBoard (cut r i k) := by
  rcases r with ⟨u,v,w,z,a,b,c⟩
  funext ⟨x,y⟩
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    rfl

lemma P_iff (r : Row) : P r ↔ ∀ (i : Fin 7) (k : ℕ), k < ht r i →
    (i ≠ 0 ∨ k ≠ 0) → ¬P (cut r i k) := by
  unfold P
  rw [lost_iff]
  constructor
  · intro h i k hk hs
    rw [← move_row]
    exact h _ _ ((loc_safe _ _ _).mpr ⟨hk,hs⟩)
  intro h a k hs
  have ex : ∃ i, loc i = a := by
    have e : ∀ j : Sq, (∃ i, loc i = j) ∨ j = (2,1) ∨ j = (2,2) := by decide
    rcases e a with h'|h'|h'
    · exact h'
    · subst a
      rcases r with ⟨u,v,w,z,b,c,d⟩
      exact absurd hs.1 (show ¬(k : ℕ∞) < 0 by simp)
    · subst a
      rcases r with ⟨u,v,w,z,b,c,d⟩
      exact absurd hs.1 (show ¬(k : ℕ∞) < 0 by simp)
  obtain ⟨i,rfl⟩ := ex
  rw [move_row]
  exact h i k ((loc_safe _ _ _).mp hs).1 ((loc_safe _ _ _).mp hs).2

lemma reply {r : Row} (i : Fin 7) (k : ℕ) (h : k < ht r i)
    (s : i ≠ 0 ∨ k ≠ 0) (p : P (cut r i k)) : ¬P r :=
  fun hl => (P_iff r).mp hl i k h s p

lemma reply_to {r s : Row} (i : Fin 7) (k : ℕ) (h : k < ht r i)
    (l : i ≠ 0 ∨ k ≠ 0) (he : cut r i k = s) (p : P s) : ¬P r :=
  reply i k h l (he.symm ▸ p)

def tinyList : List Row :=
  [(3,3,3,1,1,1,2),
   (3,2,2,1,1,1,2),
   (4,4,4,2,1,1,2),
   (4,3,3,2,1,1,2),
   (3,3,2,2,1,1,2),
   (3,2,3,2,1,1,2),
   (3,3,3,1,1,0,1),
   (3,2,2,1,1,0,1),
   (4,4,4,2,1,0,1),
   (4,3,3,2,1,0,1),
   (3,3,2,2,1,0,1),
   (3,2,3,2,1,0,1),
   (2,2,0,0,1,0,0),
   (3,2,1,0,1,0,0),
   (3,3,1,1,1,1,0),
   (2,1,2,0,1,0,0),
   (2,1,2,1,1,1,2),
   (1,1,1,0,1,0,1),
   (1,1,1,1,1,0,0),
   (1,1,1,1,0,0,1),
   (1,1,1,0,0,0,0),
   (2,0,2,0,0,0,1),
   (3,1,0,0,1,0,0),
   (3,0,1,0,0,0,1),
   (3,3,2,1,1,1,1),
   (4,4,2,2,1,1,0),
   (5,1,2,1,1,1,1),
   (2,1,1,1,1,0,1),
   (4,1,1,0,1,0,0),
   (5,1,1,1,1,1,0),
   (3,2,2,2,1,1,1),
   (4,3,2,2,1,1,1)]

namespace Tiny

/-- Each 16-bit field gives a proposed reply and the index of its destination
in the remaining list. The verifier checks legal play and exact destinations. -/
def step (r : Row) (c : ℕ) (rest : List (Row × ℕ)) : Bool :=
  (List.finRange 7).all fun i =>
    (List.range (ht r i)).all fun k =>
      let s := cut r i k
      let w := (c >>> (16 * (7*k + i.val))) % 65536
      let j := Fin.ofNat 7 w
      let m := w / 7 % 16
      if i ≠ 0 ∨ k ≠ 0 then
        decide (m < ht s j ∧ (j ≠ 0 ∨ m ≠ 0)) &&
          ((rest.map Prod.fst)[w / 112]? == some (cut s j m))
      else true

def valid : List (Row × ℕ) → Bool
  | [] => true
  | (r,c) :: rest => step r c rest && valid rest

lemma sound {cert : List (Row × ℕ)} (h : valid cert = true) :
    ∀ r ∈ cert.map Prod.fst, P r := by
  induction cert with
  | nil => simp
  | cons rc rest ih =>
    obtain ⟨r,c⟩ := rc
    rw [valid, Bool.and_eq_true] at h
    have good := ih h.2
    intro s hs
    rw [List.map_cons, List.mem_cons] at hs
    rcases hs with he | hm
    · subst s
      apply (P_iff r).mpr
      intro i k hk safe
      have test := List.all_eq_true.mp
        (List.all_eq_true.mp h.1 i (List.mem_finRange i)) k (List.mem_range.mpr hk)
      change (if i ≠ 0 ∨ k ≠ 0 then _ else true) = true at test
      rw [if_pos safe, Bool.and_eq_true] at test
      obtain ⟨hsafe, hd⟩ := test
      obtain ⟨hm, hs⟩ := of_decide_eq_true hsafe
      exact reply _ _ hm hs (good _ (List.mem_of_getElem? (eq_of_beq hd)))
    · exact good _ hm

def certificate : List (Row × ℕ) :=
  [((4,4,4,2,1,1,2),0x16001700ef0000000000000000016500f5077800750000000001d508c8077e0e730320007d0ee70e77103e0b000000),
   ((4,3,3,2,1,1,2),0x7f000000000000000000f50085070801d00000000001650858070e0e030c41023d0e770e070fce0a900000),
   ((4,4,4,2,1,0,1),0x1d601d7038f0000000000000000047503950ee100000000000004e508cf08600d930e7700000e070d970f5e0eee0000),
   ((3,2,3,2,1,1,2),0x23a0000062802b00000000002400f51062e0d2305ba031d0d970d270eee0f590000),
   ((3,3,2,2,1,1,2),0x1ca05b8023f0000000001cf0ee105be0cb30f51038d0d270cb70e7e0ee90000),
   ((3,3,3,1,1,1,2),0x15f0160054802b00000000000000e71054e0c4304df038d0cb70c470e0e0e790000),
   ((4,3,2,2,1,1,1),0x15f0000000000000000000001650d210000000000000245062806290bd3038a02b50c470bd70d9e0d2e0000),
   ((4,3,3,2,1,0,1),0x15f0000000000000000024501650cb100000000000002b5069f06300b630c4700000bd70b670d2e0cbe0000),
   ((4,4,2,2,1,1,0),0x2aa0d910000000000000000000007030cb200000000000002b604e507e40bd500000bd707e8070f0cbe0da50000),
   ((3,2,2,1,1,1,2),0x38803f50000000000000cb1038e0a830d2103fd0af70a870c4e0cb90000),
   ((3,2,2,2,1,1,1),0xb6100000000000003850c410d220a130cb1038a0a870a170bde0b6e0000),
   ((3,2,3,2,1,0,1),0x31a00000af100000000000003200bd10cb209a30a8700000a1709a70b6e0afe0000),
   ((3,3,2,1,1,1,1),0x2a50a8100000000000000000b610c4209330bd102af09a709370afe0a8e0000),
   ((3,3,2,2,1,0,1),0x23a0a11000000000000023f0af10bd208c309a70000093708c70a8e0a1e0000),
   ((3,3,3,1,1,0,1),0x1cf01d009a100000000000000000a810b6208530937000008c708570a1e09ae0000),
   ((4,3,2,1,1,1,0),0xa810000000000000000000003f309a2000000000000000001d504d408c5000008c704d803ff09ae0a950000),
   ((5,1,2,1,1,1,1),0x1c90000000000000000000000000a8200000000000000000000000008c1000000000000000001dc000007730319024c07e707770a9508ce0000),
   ((3,2,3,1,1,1,0),0x9a1000008c2000000000000000004d30a1207e5000007e70a8204d908ce09b00000),
   ((2,1,2,1,1,1,2),0x7e100000000000003f50000069305b303f9070706970b6407ed0000),
   ((3,2,2,1,1,0,1),0x7710000000000000000085109320623070700000697062707ee077e0000),
   ((3,3,1,1,1,1,0),0x3830a110000000000000000000008c20695000006970548038f077e0a1e0000),
   ((4,1,1,1,1,1,1),0x77100000000000000000000000002a5000000000000000000000000054303f302ae05b70547086507850000),
   ((4,1,2,1,1,0,1),0x7e200000000000000000000000006210000000000000000023e000004d305b70000054704d707f5062e0000),
   ((4,2,1,1,1,0,1),0x69100000000000000000000000001c80000000000000000000001ce04630547000004d70467062e06a50000),
   ((5,1,1,1,1,1,0),0x2a30000000000000000000000000702000000000000000000000000085100000000000000000000000004d5000004d7039502bc0715085e0000),
   ((4,2,2,0,1,0,0),0x62100000000000000000000000002a80000000000000000016502ae07740000000007770000054e06350000),
   ((4,0,2,0,0,0,2),0x549000000000000000000000000046d046e00000000000005550000085205c5000000000000085700000000),
   ((4,1,2,1,0,0,0),0x541000000000000000000000000077200000000000000000245000006930000000000000697077e05550000),
   ((2,1,1,1,1,0,1),0x2330317000002a70237070406960000),
   ((3,2,1,0,1,0,0),0x6210000000000000000000004d205b40000000005b70000038e062e0000),
   ((4,0,3,0,0,0,0),0x40000000000000000000405000005b9000000000000000005be000006920000000000000000069700000000),
   ((4,1,1,0,1,0,0),0x3f2000000000000000000000000054100000000000000000000000004d40000000004d700000405054e0000),
   ((2,1,2,0,1,0,0),0x4d1000004640000000004670000054404d90000),
   ((3,1,1,1,0,0,0),0x46100000000000000000000000003f300000000000003f704de046e0000),
   ((1,1,1,0,1,0,1),0x38400000386000004d104d20000),
   ((1,1,1,1,0,0,1),0x313000000000316046104620000),
   ((1,1,1,1,1,0,0),0x2a302a403f103f20000),
   ((2,0,2,0,0,0,1),0x2a60000038202a9000000000000038700000000),
   ((2,2,0,0,1,0,0),0x2a403110000000002a80000000003170000),
   ((3,0,1,0,0,0,1),0x1c600000000000000000000000002a201ce00000000000002a700000000),
   ((3,0,2,0,0,0,0),0x1590000000000000000015e000002320000000000000000023700000000),
   ((3,1,0,0,1,0,0),0x15400000000000000000000000001c100000000015e0000000001c70000),
   ((3,2,0,0,0,0,0),0xe80000000000000000000000ee01510000000000000000000001570000),
   ((1,1,1,0,0,0,0),0xe100e20000),
   ((2,0,1,0,0,0,0),0x720000000000000000007700000000),
   ((2,1,0,0,0,0,0),0x10000000000000000000000070000),
   ((1,0,0,0,0,0,0),0x0)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
lemma verified : valid certificate = true := by decide +kernel

end Tiny

lemma tiny (r : Row) (hr : r ∈ tinyList) : P r := by
  have included : tinyList.all (fun q => decide (q ∈ Tiny.certificate.map Prod.fst)) =
      true := by decide +kernel
  exact Tiny.sound Tiny.verified r (of_decide_eq_true (List.all_eq_true.mp included r hr))

/-- The two finite 2-by-2 families from Huddleston and Shurman,
*Transfinite Chomp*, §11 (PA1 and PB1), proved together by the height
of the origin column. -/
private lemma bare_both (p : ℕ) :
    (∀ v w : ℕ, v + w = p → P (p+1,v,w,min v w,0,0,0)) ∧
    P (p+1,p+1,p+1,p,0,0,0) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have first : ∀ v w : ℕ, v + w = p → P (p+1,v,w,min v w,0,0,0) := by
      intro v w hv
      rw [P_iff]
      intro i k hk hs
      fin_cases i <;> simp [ht, cut] at hk hs ⊢
      · by_cases hw : w < k
        · refine reply_to 1 (k - 1 - w) (by simp [ht]; omega) (Or.inl (by decide)) ?_
            ((ih (k-1) (by omega)).1 (k-1-w) w (by omega))
          simp [cut]; omega
        by_cases hl : v < k
        · refine reply_to 2 (k - 1 - v) (by simp [ht]; omega) (Or.inl (by decide)) ?_
            ((ih (k-1) (by omega)).1 v (k-1-v) (by omega))
          simp [cut]; omega
        refine reply_to 3 (k-1) (by simp [ht]; omega) (Or.inl (by decide)) ?_
          ((ih (k-1) (by omega)).2)
        simp [cut]; omega
      · refine reply_to 0 (k+w+1) (by simp [ht]; omega) (Or.inr (by omega)) ?_
          ((ih (k+w) (by omega)).1 k w rfl)
        simp [cut]; omega
      · refine reply_to 0 (v+k+1) (by simp [ht]; omega) (Or.inr (by omega)) ?_
          ((ih (v+k) (by omega)).1 v k rfl)
        simp [cut]; omega
      · refine reply_to 0 (k+1) (by simp [ht]; omega) (Or.inr (by omega)) ?_
          ((ih k (by omega)).2)
        simp [cut]; omega
    refine ⟨first, (P_iff _).mpr ?_⟩
    intro i k hk hs
    fin_cases i <;> simp [ht, cut] at hk hs ⊢
    · refine reply_to 3 (k-1) (by simp [ht]; omega) (Or.inl (by decide)) ?_
        ((ih (k-1) (by omega)).2)
      simp [cut]; omega
    · refine reply_to 2 (p-k) (by simp [ht]) (Or.inl (by decide)) ?_
        (first k (p-k) (by omega))
      simp [cut]; omega
    · refine reply_to 1 (p-k) (by simp [ht]) (Or.inl (by decide)) ?_
        (first (p-k) k (by omega))
      simp [cut]; omega
    · refine reply_to 0 (k+1) (by simp [ht]; omega) (Or.inr (by omega)) ?_
        ((ih k hk).2)
      simp [cut]; omega

lemma pairV (p : ℕ) : P (p+1,p,0,0,0,0,0) := by
  simpa using (bare_both p).1 p 0 (by omega)

lemma pairW (p : ℕ) : P (p+1,0,p,0,0,0,0) := by
  simpa using (bare_both p).1 0 p (by omega)

lemma bare (p : ℕ) : P (p+1,p+1,p+1,p,0,0,0) := (bare_both p).2

lemma tall (p : ℕ) (hp : 1 ≤ p) : P (p+2,1,p,1,0,0,0) := by
  simpa only [min_eq_left hp] using (bare_both (p+1)).1 1 p (by omega)

/-- Steal any response that would also have removed the top cell in
the centre. Only four kinds of response can spare that cell. -/
lemma steal (h : ℕ) (hh : 3 ≤ h) : ¬P (h,h-1,h,h-1,1,1,0) := by
  intro hp
  refine (P_iff _).mp hp 3 (h-2) (by simp [ht]; omega) (Or.inl (by decide)) ?_
  rw [P_iff]
  intro i k hk hs
  fin_cases i <;> simp [ht, cut] at hk hs ⊢
  · by_cases hl : k ≤ h-2
    · intro hlow
      exact (reply_to 0 k (by simp [ht]; omega) (Or.inr hs) (by simp [cut]; omega) hlow) hp
    refine reply_to 4 0 (by simp [ht]; omega) (Or.inl (by decide)) ?_ (bare (h-2))
    simp [cut]; omega
  · intro hlow
    exact (reply_to 1 k (by simp [ht]; omega) (Or.inl (by decide)) (by simp [cut]; omega) hlow) hp
  · by_cases hl : k ≤ h-2
    · intro hlow
      exact (reply_to 2 k (by simp [ht]; omega) (Or.inl (by decide)) (by simp [cut]; omega) hlow) hp
    refine reply_to 1 0 (by simp [ht]; omega) (Or.inl (by decide)) ?_ (pairW (h-1))
    simp [cut]; omega
  · intro hlow
    exact (reply_to 3 k (by simp [ht]; omega) (Or.inl (by decide)) (by simp [cut]; omega) hlow) hp
  · refine reply_to 2 0 (by simp [ht]; omega) (Or.inl (by decide)) ?_ (pairV (h-1))
    simp [cut]; omega
  · refine reply_to 0 1 (by simp [ht]; omega) (by decide) ?_
      (tiny (1,1,1,1,1,0,0) (by decide))
    simp [cut]; omega

set_option maxHeartbeats 1800000 in
lemma family (p q : ℕ) (h : q ≤ p) : P (p+2,q+2,p,q,1,min q 1,0) := by
  induction p using Nat.strong_induction_on generalizing q with
  | h p ip =>
    by_cases hp : p < 2
    · interval_cases p <;> interval_cases q <;> exact tiny _ (by decide)
    induction q using Nat.strong_induction_on with
    | h q iq =>
      apply (P_iff _).mpr
      intro i k hk hs
      fin_cases i <;> simp [ht, cut] at hk hs ⊢
      · by_cases hbig : k ≥ 2
        · refine reply_to 2 (k-2) ?_ (Or.inl (by decide)) ?_
            (ip (k-2) (by omega) (min q (k-2)) (by omega))
          all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq]
          all_goals omega
        by_cases hq : q = 0
        · refine reply_to 4 0 ?_ (by decide) ?_ (tiny (1,1,1,0,0,0,0) (by decide))
          all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq, and_true]
          all_goals omega
        · refine reply_to 5 0 ?_ (by decide) ?_ (tiny (1,1,1,1,1,0,0) (by decide))
          all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq, and_true]
          all_goals omega
      · by_cases hbig : k ≥ 2
        · refine reply_to 3 (k-2) ?_ (Or.inl (by decide)) ?_ (iq (k-2) (by omega) (by omega))
          all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq, true_and, and_true]
          all_goals omega
        by_cases hk0 : k = 0
        · refine reply_to 0 (p+1) ?_ (Or.inr (Nat.succ_ne_zero _)) ?_ (pairW p)
          all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq]
          all_goals omega
        by_cases hq : q = 0
        · refine reply_to 0 2 ?_ (by decide) ?_ (tiny (2,1,2,0,1,0,0) (by decide))
          all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq]
          all_goals omega
        · refine reply_to 4 0 ?_ (by decide) ?_ (tall p (by omega))
          all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq, true_and, and_true]
          all_goals omega
      · refine reply_to 0 (k+2) ?_ (Or.inr (Nat.succ_ne_zero _)) ?_ (ip k (by omega) (min q k) (by omega))
        all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq]
        all_goals omega
      · refine reply_to 1 (k+2) ?_ (Or.inl (by decide)) ?_ (iq k (by omega) (by omega))
        all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq, true_and, and_true]
        all_goals omega
      · by_cases hq : q = 0
        · refine reply_to 0 1 ?_ (by decide) ?_ (tiny (1,1,1,0,0,0,0) (by decide))
          all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq]
          all_goals omega
        · refine reply_to 1 1 ?_ (by decide) ?_ (tall p (by omega))
          all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq, true_and, and_true]
          all_goals omega
      · refine reply_to 0 1 ?_ (by decide) ?_ (tiny (1,1,1,1,1,0,0) (by decide))
        all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq]
        all_goals omega

set_option maxHeartbeats 1000000 in
lemma east2 (y : ℕ) (h : 2 ≤ y) : P (y+2,y,0,0,2,0,0) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    apply (P_iff _).mpr
    intro i k hk hs
    fin_cases i <;> simp [ht, cut] at hk hs ⊢
    · by_cases hbig : k ≥ 4
      · refine reply_to 1 (k-2) ?_ (Or.inl (by decide)) ?_ (ih (k-2) (by omega) (by omega))
        all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq, true_and, and_true]
        all_goals omega
      by_cases h3 : k = 3
      · refine reply_to 1 1 ?_ (by decide) ?_ (tiny (3,1,0,0,1,0,0) (by decide))
        all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq, true_and, and_true]
        all_goals omega
      by_cases h2 : k = 2
      · refine reply_to 4 1 ?_ (by decide) ?_ (tiny (2,2,0,0,1,0,0) (by decide))
        all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq, true_and, and_true]
        all_goals omega
      · refine reply_to 1 0 ?_ (by decide) ?_ (pairV 0)
        all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq, true_and, and_true]
        all_goals omega
    · by_cases hbig : k ≥ 2
      · refine reply_to 0 (k+2) ?_ (Or.inr (Nat.succ_ne_zero _)) ?_ (ih k (by omega) (by omega))
        all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq]
        all_goals omega
      by_cases h0 : k = 0
      · refine reply_to 0 1 ?_ (by decide) ?_ (pairV 0)
        all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq]
        all_goals omega
      · refine reply_to 0 3 ?_ (by decide) ?_ (tiny (3,1,0,0,1,0,0) (by decide))
        all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq]
        all_goals omega
    · by_cases h0 : k = 0
      · refine reply_to 0 (y+1) ?_ (Or.inr (Nat.succ_ne_zero _)) ?_ (pairV y)
        all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq]
        all_goals omega
      · refine reply_to 0 2 ?_ (by decide) ?_ (tiny (2,2,0,0,1,0,0) (by decide))
        all_goals simp only [cut, ht, Matrix.cons_val, Prod.mk.injEq]
        all_goals omega

lemma west2 (y : ℕ) (h : 2 ≤ y) : P (y+2,0,y,0,0,0,2) := by
  have e : asBoard (y+2,0,y,0,0,0,2) =
      fun i => asBoard (y+2,y,0,0,2,0,0) i.swap := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> rfl
  unfold P
  rw [e, transpose]
  exact east2 y h

lemma inner2 (y : ℕ) (h : 2 ≤ y) : P (y+2,y,1,1,1,0,1) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    apply (P_iff _).mpr
    intro i k hk hs
    fin_cases i <;> simp [ht] at hk <;> simp [cut]
    · have hk0 : k ≠ 0 := hs.resolve_left (by decide)
      by_cases hk1 : k = 1
      · refine reply_to 3 0 ?_ (by decide) ?_ (tiny (1,1,1,0,1,0,1) (by decide)) <;>
          simp [ht, cut] <;> omega
      by_cases hk2 : k = 2
      · refine reply_to 2 0 ?_ (by decide) ?_ (tiny (2,2,0,0,1,0,0) (by decide)) <;>
          simp [ht, cut] <;> omega
      by_cases hk3 : k = 3
      · refine reply_to 1 0 ?_ (by decide) ?_ (tiny (3,0,1,0,0,0,1) (by decide)) <;>
          simp [ht, cut] <;> omega
      refine reply_to 1 (k-2) ?_ (Or.inl (by decide)) ?_
        (ih (k-2) (by omega) (by omega)) <;> simp [ht, cut] <;> omega
    · by_cases hk0 : k = 0
      · refine reply_to 0 3 ?_ (by decide) ?_ (tiny (3,0,1,0,0,0,1) (by decide)) <;>
          simp [ht, cut] <;> omega
      by_cases hk1 : k = 1
      · refine reply_to 0 2 ?_ (by decide) ?_ (tiny (2,1,1,1,1,0,1) (by decide)) <;>
          simp [ht, cut] <;> omega
      refine reply_to 0 (k+2) ?_ (Or.inr (by omega)) ?_
        (ih k hk (by omega)) <;> simp [ht, cut] <;> omega
    · refine reply_to 0 2 ?_ (by decide) ?_ (tiny (2,2,0,0,1,0,0) (by decide)) <;>
        simp [ht, cut] <;> omega
    · refine reply_to 0 1 ?_ (by decide) ?_ (tiny (1,1,1,0,1,0,1) (by decide)) <;>
        simp [ht, cut]
      omega
    · refine reply_to 0 1 ?_ (by decide) ?_ (tiny (1,1,1,1,0,0,1) (by decide)) <;>
        simp [ht, cut]
      omega
    · refine reply_to 0 1 ?_ (by decide) ?_ (tiny (1,1,1,1,1,0,0) (by decide)) <;>
        simp [ht, cut]
      omega

lemma inner2T (y : ℕ) (h : 2 ≤ y) : P (y+2,1,y,1,1,0,1) := by
  have ht : asBoard (y+2,1,y,1,1,0,1) =
      fun i => asBoard (y+2,y,1,1,1,0,1) i.swap := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> rfl
  unfold P
  rw [ht, transpose]
  exact inner2 y h

lemma inner3 (y : ℕ) (h : 1 ≤ y) : P (y+3,y,1,1,1,1,1) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    apply (P_iff _).mpr
    intro i k hk hs
    fin_cases i <;> simp [ht] at hk <;> simp [cut]
    · have hk0 : k ≠ 0 := hs.resolve_left (by decide)
      by_cases hk1 : k = 1
      · refine reply_to 3 0 ?_ (by decide) ?_ (tiny (1,1,1,0,1,0,1) (by decide)) <;>
          simp [ht, cut] <;> omega
      by_cases hk2 : k = 2
      · by_cases hy : y = 1
        · refine reply_to 5 0 ?_ (by decide) ?_ (tiny (2,1,1,1,1,0,1) (by decide)) <;>
            simp [ht, cut] <;> omega
        refine reply_to 2 0 ?_ (by decide) ?_ (tiny (2,2,0,0,1,0,0) (by decide)) <;>
          simp [ht, cut] <;> omega
      by_cases hk3 : k = 3
      · refine reply_to 1 0 ?_ (by decide) ?_ (tiny (3,0,1,0,0,0,1) (by decide)) <;>
          simp [ht, cut] <;> omega
      refine reply_to 1 (k-3) ?_ (Or.inl (by decide)) ?_
        (ih (k-3) (by omega) (by omega)) <;> simp [ht, cut] <;> omega
    · by_cases hk0 : k = 0
      · refine reply_to 0 3 ?_ (by decide) ?_ (tiny (3,0,1,0,0,0,1) (by decide)) <;>
          simp [ht, cut] <;> omega
      refine reply_to 0 (k+3) ?_ (Or.inr (by omega)) ?_
        (ih k hk (by omega)) <;> simp [ht, cut] <;> omega
    · by_cases hy : y = 1
      · refine reply_to 0 3 ?_ (by decide) ?_ (tiny (3,1,0,0,1,0,0) (by decide)) <;>
          simp [ht, cut] <;> omega
      refine reply_to 0 2 ?_ (by decide) ?_ (tiny (2,2,0,0,1,0,0) (by decide)) <;>
        simp [ht, cut]
      omega
    · refine reply_to 0 1 ?_ (by decide) ?_ (tiny (1,1,1,0,1,0,1) (by decide)) <;>
        simp [ht, cut]
      omega
    · refine reply_to 0 1 ?_ (by decide) ?_ (tiny (1,1,1,1,0,0,1) (by decide)) <;>
        simp [ht, cut]
      omega
    · by_cases hy : y = 1
      · refine reply_to 0 2 ?_ (by decide) ?_ (tiny (2,1,1,1,1,0,1) (by decide)) <;>
          simp [ht, cut]
        omega
      refine reply_to 0 (y+2) ?_ (Or.inr (by omega)) ?_ (inner2 y (by omega)) <;>
        simp [ht, cut]
      omega
    · by_cases hy : y = 1
      · refine reply_to 3 0 ?_ (by decide) ?_ (tiny (4,1,1,0,1,0,0) (by decide)) <;>
          simp [ht, cut]
        omega
      by_cases hy2 : y = 2
      · refine reply_to 1 1 ?_ (by decide) ?_ (tiny (5,1,1,1,1,1,0) (by decide)) <;>
          simp [ht, cut] <;> omega
      refine reply_to 0 3 ?_ (by decide) ?_ (tiny (3,3,1,1,1,1,0) (by decide)) <;>
        simp [ht, cut] <;> omega

namespace DoubleCore

def db (w z a b c : ℕ) : Board :=
  fun i => ![![(⊤ : ℕ∞),⊤,(a:ℕ∞)],![(w:ℕ∞),(z:ℕ∞),(b:ℕ∞)],![(c:ℕ∞),0,0]] i.1 i.2

lemma cap_eq (w z a b c k : ℕ) : bite (db w z a b c) 0 k =
    asBoard (k,k,min w k,min z k,min a k,min b k,min c k) := by
  -- Same coordinate expansion as the finite rows.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/proofs/mo-229225.lean#L96-L99 (via LTS Wiki)
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    rfl

lemma cap_reply {w z a b c : ℕ} (k : ℕ) (hk : 0 < k)
    (p : P (k,k,min w k,min z k,min a k,min b k,min c k)) :
    ¬ Lost (db w z a b c) := by
  intro hl
  apply (lost_iff _).mp hl 0 k ⟨ENat.natCast_lt_top _, Or.inr hk.ne'⟩
  rw [cap_eq]
  exact p

set_option maxHeartbeats 1800000 in
lemma db_intro (w z a b c : ℕ)
    (ho : ∀ k : ℕ, 0 < k → ¬P (k,k,min w k,min z k,min a k,min b k,min c k))
    (ha : ∀ k < a, ¬ Lost (db w z k (min b k) c))
    (hw : ∀ k < w, ¬ Lost (db k (min z k) a (min b k) (min c k)))
    (hz : ∀ k < z, ¬ Lost (db w k a (min b k) c))
    (hb : ∀ k < b, ¬ Lost (db w z a k c))
    (hc : ∀ k < c, ¬ Lost (db w z a b k)) :
    Lost (db w z a b c) := by
  rw [lost_iff]
  rintro ⟨i,j⟩ k hs
  fin_cases i <;> fin_cases j
  · change ¬Lost (bite _ 0 k)
    rw [cap_eq]
    exact ho k (Nat.pos_of_ne_zero (hs.2.resolve_left (by decide)))
  · apply bean
    · rintro ⟨i,j⟩ hi
      fin_cases i <;> fin_cases j <;> simp [bite, db, Prod.le_def] at hi ⊢
    · exact ENat.natCast_lt_top _
  all_goals have hk := hs.1
  all_goals simp [db] at hk
  · convert ha k hk using 2
    funext ⟨u,v⟩
    fin_cases u <;> fin_cases v <;>
      first | rfl | exact min_eq_right (ENat.natCast_le_natCast.mpr hk.le)
  · convert hw k hk using 2
    funext ⟨u,v⟩
    fin_cases u <;> fin_cases v <;>
      first | rfl | exact min_eq_right (ENat.natCast_le_natCast.mpr hk.le)
  · convert hz k hk using 2
    funext ⟨u,v⟩
    fin_cases u <;> fin_cases v <;>
      first | rfl | exact min_eq_right (ENat.natCast_le_natCast.mpr hk.le)
  · convert hb k hk using 2
    funext ⟨u,v⟩
    fin_cases u <;> fin_cases v <;>
      first | rfl | exact min_eq_right (ENat.natCast_le_natCast.mpr hk.le)
  · convert hc k hk using 2
    funext ⟨u,v⟩
    fin_cases u <;> fin_cases v <;>
      first | rfl | exact min_eq_right (ENat.natCast_le_natCast.mpr hk.le)

lemma early (k : ℕ) (hk : 0 < k) (hh : k ≤ 5) :
    ¬P (k,k,min 2 k,min 2 k,min 1 k,min 1 k,min 1 k) := by
  interval_cases k
  · exact reply 4 0 (by decide) (by decide) (tiny _ (by decide))
  · exact reply 2 0 (by decide) (by decide) (tiny _ (by decide))
  · exact reply 3 1 (by decide) (by decide) (tiny _ (by decide))
  · exact reply 6 0 (by decide) (by decide) (tiny _ (by decide))
  · exact reply 1 1 (by decide) (by decide) (tiny _ (by decide))

set_option maxHeartbeats 1900000 in
lemma inner_large (v : ℕ) (hv : 4 ≤ v) : P (v+2,v,2,2,1,1,1) := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    apply (P_iff _).mpr
    intro i k hk hs
    obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    all_goals simp [ht] at hk
    · by_cases he : k ≤ 5
      · by_cases hk' : k ≤ v
        · have hh : 0 < k := Nat.pos_of_ne_zero (hs.resolve_left (by decide))
          simpa [cut, min_eq_right hk', min_eq_right hk.le] using early k hh he
        have hv' : v = 4 := by omega
        have hk'' : k = 5 := by omega
        subst v k
        exact reply 1 1 (by decide) (by decide) (tiny _ (by decide))
      refine reply_to 1 (k-2) ?_ (Or.inl (by decide)) ?_ (ih (k-2) (by omega) (by omega))
      all_goals simp [ht,cut]
      all_goals omega
    · by_cases he : k < 4
      · interval_cases k
        · refine reply_to 0 2 ?_ (by decide) ?_ (tiny (2,0,2,0,0,0,1) (by decide))
          all_goals simp [cut,ht]
          all_goals omega
        · refine reply_to 0 5 ?_ (by decide) ?_ (tiny (5,1,2,1,1,1,1) (by decide))
          all_goals simp [cut,ht]
          all_goals omega
        · refine reply_to 0 3 ?_ (by decide) ?_ (tiny (3,2,2,2,1,1,1) (by decide))
          all_goals simp [cut,ht]
          all_goals omega
        · refine reply_to 0 4 ?_ (by decide) ?_ (tiny (4,3,2,2,1,1,1) (by decide))
          all_goals simp [cut,ht]
          all_goals omega
      refine reply_to 0 (k+2) ?_ (by omega) ?_ (ih k hk (by omega))
      all_goals simp [cut,ht]
      all_goals omega
    · interval_cases k
      · refine reply_to 0 2 ?_ (by decide) ?_ (tiny (2,2,0,0,1,0,0) (by decide))
        all_goals simp [cut,ht]
        all_goals omega
      · refine reply_to 1 (v-1) ?_ (Or.inl (by decide)) ?_ (inner3 (v-1) (by omega))
        all_goals simp [cut,ht]
        all_goals omega
    · interval_cases k
      · refine reply_to 0 1 ?_ (by decide) ?_ (tiny (1,1,1,0,1,0,1) (by decide))
        all_goals simp [cut,ht]
        all_goals omega
      · refine reply_to 0 3 ?_ (by decide) ?_ (tiny (3,3,2,1,1,1,1) (by decide))
        all_goals simp [cut,ht]
        all_goals omega
    · refine reply_to 0 1 ?_ (by decide) ?_ (tiny (1,1,1,1,0,0,1) (by decide))
      all_goals simp [cut,ht]
      all_goals omega
    · refine reply_to 0 3 ?_ (by decide) ?_ (tiny (3,3,2,2,1,0,1) (by decide))
      all_goals simp [cut,ht]
      all_goals omega
    · refine reply_to 0 4 ?_ (by decide) ?_ (tiny (4,4,2,2,1,1,0) (by decide))
      all_goals simp [cut,ht]
      all_goals omega

end DoubleCore

open DoubleCore

lemma twoEmpty : Lost (fun i => ![![⊤,⊤,0],![0,0,0],![0,0,0]] i.1 i.2) := by
  apply db_intro 0 0 0 0 0
  · intro k hk
    refine reply_to 1 (k-1) ?_ (Or.inl (by decide)) ?_ (pairV (k-1))
    all_goals simp [ht, cut]
    all_goals omega
  all_goals simp

lemma twoEmptyT : Lost (fun i => ![![⊤,0,0],![⊤,0,0],![0,0,0]] i.1 i.2) := by
  convert (transpose (db 0 0 0 0 0)).mpr twoEmpty using 1
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> rfl

lemma twoSmall : Lost (fun i => ![![⊤,⊤,1],![1,1,0],![1,0,0]] i.1 i.2) := by
  apply db_intro 1 1 1 0 1
  · intro k hk
    by_cases he : k ≤ 3
    · interval_cases k
      · exact reply 4 0 (by decide) (by decide) (tiny _ (by decide))
      · exact reply 2 0 (by decide) (by decide) (tiny _ (by decide))
      · exact reply 1 0 (by decide) (by decide) (tiny _ (by decide))
    refine reply_to 1 (k-2) ?_ (Or.inl (by decide)) ?_ (inner2 (k-2) (by omega))
    all_goals simp [ht, cut]
    all_goals omega
  · intro k hk
    interval_cases k
    exact cap_reply 1 (by decide) (tiny _ (by decide))
  · intro k hk
    interval_cases k
    exact cap_reply 2 (by decide) (tiny _ (by decide))
  · intro k hk
    interval_cases k
    exact cap_reply 1 (by decide) (tiny _ (by decide))
  · simp
  · intro k hk
    interval_cases k
    exact cap_reply 1 (by decide) (tiny _ (by decide))

lemma twoLarge : Lost (fun i => ![![⊤,⊤,1],![2,2,1],![1,0,0]] i.1 i.2) := by
  apply db_intro 2 2 1 1 1
  · intro k hk
    by_cases he : k ≤ 5
    · exact early k hk he
    refine reply_to 1 (k-2) ?_ (Or.inl (by decide)) ?_ (inner_large (k-2) (by omega))
    all_goals simp [ht, cut]
    all_goals omega
  · intro k hk
    interval_cases k
    exact cap_reply 1 (by decide) (tiny _ (by decide))
  · intro k hk
    interval_cases k
    · exact cap_reply 2 (by decide) (tiny _ (by decide))
    · intro hl
      apply (lost_iff _).mp hl (1,2) 0 ⟨by decide, by decide⟩
      have he : bite (db 1 1 1 1 1) (1,2) 0 = db 1 1 1 0 1 := by
        funext ⟨i,j⟩
        fin_cases i <;> fin_cases j <;> rfl
      change Lost (bite (db 1 1 1 1 1) (1,2) 0)
      rw [he]
      exact twoSmall
  · intro k hk
    interval_cases k
    · exact cap_reply 1 (by decide) (tiny _ (by decide))
    · exact cap_reply 3 (by decide) (tiny _ (by decide))
  · intro k hk
    interval_cases k
    exact cap_reply 3 (by decide) (tiny _ (by decide))
  · intro k hk
    interval_cases k
    exact cap_reply 4 (by decide) (tiny _ (by decide))

/-- The two collars are indexed by b=0 and b=1. The four shapes
    have (u-v,u-w,min v w-z) equal to 002,111,010 or 100. -/
private def rayShape (u v w z b : ℕ) : Prop :=
  b ≤ 1 ∧ ((1 ≤ z ∧ u = z+2 ∧ ((v = z+2 ∧ w = z+2) ∨ (v = z+1 ∧ w = z+1))) ∨
    (2 ≤ z ∧ u = z+1 ∧ ((v = z+1 ∧ w = z) ∨ (v = z ∧ w = z+1))))

private def rayPrev (s : ℕ) : Prop :=
  ∀ u v w z b : ℕ, u+v+w+z+b < s → rayShape u v w z b → P (u,v,w,z,1,b,b+1)

private lemma rayBase (u v w z b : ℕ) (hc : rayShape u v w z b) (hz : z ≤ 2) :
    P (u,v,w,z,1,b,b+1) := by
  apply tiny
  rcases hc with ⟨hb, ⟨hz', hu, ⟨hv, hw⟩|⟨hv, hw⟩⟩|⟨hz', hu, ⟨hv, hw⟩|⟨hv, hw⟩⟩⟩
  all_goals interval_cases z <;> interval_cases b <;> subst_vars <;> decide

section
variable {u v w z b : ℕ}

private lemma rayOrigin (hc : rayShape u v w z b) (hz : 3 ≤ z)
    (ih : rayPrev (u+v+w+z+b)) (k : ℕ) (h : k < u) (hk : k ≠ 0) :
    ¬P (cut (u,v,w,z,1,b,b+1) 0 k) := by
  unfold rayShape at hc
  by_cases h₁ : k = 1
  · refine reply_to 3 0 ?_ ?_ ?_ (tiny (1,1,1,0,1,0,1) (by decide)) <;> simp [ht, cut] <;> omega
  by_cases h₂ : k = 2
  · by_cases hb : b = 1
    · refine reply_to 1 1 ?_ ?_ ?_ (tiny (2,1,2,1,1,1,2) (by decide)) <;> simp [ht, cut] <;> omega
    · refine reply_to 1 0 ?_ ?_ ?_ (tiny (2,0,2,0,0,0,1) (by decide)) <;> simp [ht, cut] <;> omega
  refine reply_to 3 (k-2) ?_ ?_ ?_ (ih k k k (k-2) b (by omega)
    (by unfold rayShape; omega)) <;> simp [ht, cut] <;> omega

private lemma rayCenter (hc : rayShape u v w z b) (hz : 3 ≤ z)
    (ih : rayPrev (u+v+w+z+b)) (k : ℕ) (h : k < z) :
    ¬P (cut (u,v,w,z,1,b,b+1) 3 k) := by
  unfold rayShape at hc
  by_cases h₀ : k = 0
  · refine reply_to 0 1 ?_ ?_ ?_ (tiny (1,1,1,0,1,0,1) (by decide)) <;> simp [ht, cut] <;> omega
  by_cases h₂ : k+2 < u
  · refine reply_to 0 (k+2) ?_ ?_ ?_ (ih (k+2) (k+2) (k+2) k b
      (by omega) (by unfold rayShape; omega)) <;> simp [ht, cut] <;> omega
  have p := ih u z z k b (by omega) (by unfold rayShape; omega)
  by_cases h₃ : v = z
  · refine reply_to 2 z ?_ ?_ ?_ p <;> simp [ht, cut] <;> omega
  · refine reply_to 1 z ?_ ?_ ?_ p <;> simp [ht, cut] <;> omega

private lemma rayV (hc : rayShape u v w z b) (hz : 3 ≤ z)
    (ih : rayPrev (u+v+w+z+b)) (k : ℕ) (h : k < v) :
    ¬P (cut (u,v,w,z,1,b,b+1) 1 k) := by
  unfold rayShape at hc
  by_cases h₀ : k = 0
  · by_cases hb : b = 0
    · refine reply_to 0 2 ?_ ?_ ?_ (tiny (2,0,2,0,0,0,1) (by decide)) <;> simp [ht, cut] <;> omega
    · refine reply_to 2 (u-2) ?_ ?_ ?_ (west2 (u-2) (by omega)) <;> simp [ht, cut] <;> omega
  by_cases h₁ : k = 1
  · by_cases hb : b = 0
    · refine reply_to 2 (u-2) ?_ ?_ ?_ (inner2T (u-2) (by omega)) <;> simp [ht, cut] <;> omega
    · refine reply_to 0 2 ?_ ?_ ?_ (tiny (2,1,2,1,1,1,2) (by decide)) <;> simp [ht, cut] <;> omega
  by_cases h₂ : k+1 < u
  · refine reply_to 0 (k+1) ?_ ?_ ?_ (ih (k+1) k (k+1) k b
      (by omega) (by unfold rayShape; omega)) <;> simp [ht, cut] <;> omega
  by_cases h₃ : k = z
  · refine reply_to 3 (z-1) ?_ ?_ ?_ (ih u z z (z-1) b
      (by omega) (by unfold rayShape; omega)) <;> simp [ht, cut] <;> omega
  · refine reply_to 2 k ?_ ?_ ?_ (ih u k k z b
      (by omega) (by unfold rayShape; omega)) <;> simp [ht, cut] <;> omega

private lemma raySideW (hc : rayShape u v w z b) (hz : 3 ≤ z)
    (ih : rayPrev (u+v+w+z+b)) (k : ℕ) (h : k < w) :
    ¬P (cut (u,v,w,z,1,b,b+1) 2 k) := by
  unfold rayShape at hc
  by_cases h₀ : k = 0
  · refine reply_to 0 2 ?_ ?_ ?_ (tiny (2,2,0,0,1,0,0) (by decide)) <;> simp [ht, cut] <;> omega
  by_cases h₁ : k = 1
  · by_cases hb : b = 0
    · refine reply_to 1 (u-2) ?_ ?_ ?_ (inner2 (u-2) (by omega)) <;> simp [ht, cut] <;> omega
    · refine reply_to 1 (u-3) ?_ ?_ ?_ (inner3 (u-3) (by omega)) <;> simp [ht, cut] <;> omega
  by_cases h₂ : k+1 < u
  · refine reply_to 0 (k+1) ?_ ?_ ?_ (ih (k+1) (k+1) k k b
      (by omega) (by unfold rayShape; omega)) <;> simp [ht, cut] <;> omega
  by_cases h₃ : k = z
  · refine reply_to 3 (z-1) ?_ ?_ ?_ (ih u z z (z-1) b
      (by omega) (by unfold rayShape; omega)) <;> simp [ht, cut] <;> omega
  · refine reply_to 1 k ?_ ?_ ?_ (ih u k k z b
      (by omega) (by unfold rayShape; omega)) <;> simp [ht, cut] <;> omega

private lemma rayTailC (hc : rayShape u v w z b) (hz : 3 ≤ z)
    (ih : rayPrev (u+v+w+z+b)) (k : ℕ) (h : k < b+1) :
    ¬P (cut (u,v,w,z,1,b,b+1) 6 k) := by
  unfold rayShape at hc
  by_cases hb : b = 0
  · refine reply_to 0 1 ?_ ?_ ?_ (tiny (1,1,1,1,1,0,0) (by decide)) <;> simp [ht, cut] <;> omega
  by_cases h₁ : k = 1
  · refine reply_to 5 0 ?_ ?_ ?_ (ih u v w z 0
      (by omega) (by unfold rayShape; omega)) <;> simp [ht, cut] <;> omega
  by_cases h₂ : w+1 = u
  · refine reply_to 1 0 ?_ ?_ ?_ (pairW w) <;> simp [ht, cut] <;> omega
  by_cases h₃ : z+1 = u
  · have he : cut (u,v,w,z,1,b,b+1) 6 k = (u,u-1,u,u-1,1,1,0) := by
      simp [cut]; omega
    rw [he]
    exact steal u (by omega)
  · refine reply_to 2 z ?_ ?_ ?_ (family z z le_rfl) <;> simp [ht, cut] <;> omega

private lemma rayStep (hc : rayShape u v w z b) (hz : 3 ≤ z)
    (ih : rayPrev (u+v+w+z+b)) : P (u,v,w,z,1,b,b+1) := by
  rw [P_iff]
  intro i k h g
  fin_cases i
  · exact rayOrigin hc hz ih k h (g.resolve_left (by decide))
  · exact rayV hc hz ih k h
  · exact raySideW hc hz ih k h
  · exact rayCenter hc hz ih k h
  · change k < 1 at h
    refine reply_to 0 1 ?_ ?_ ?_ (tiny (1,1,1,1,0,0,1) (by decide)) <;> simp [ht, cut] <;>
      unfold rayShape at hc <;> omega
  · change k < b at h
    unfold rayShape at hc
    refine reply_to 6 1 ?_ ?_ ?_ (ih u v w z 0
      (by omega) (by unfold rayShape; omega)) <;> simp [ht, cut] <;> omega
  · exact rayTailC hc hz ih k h

private lemma rayProof (hc : rayShape u v w z b) : P (u,v,w,z,1,b,b+1) := by
  generalize hs : u+v+w+z+b = s
  induction s using Nat.strong_induction_on generalizing u v w z b with
  | h s ih =>
    by_cases hz : z ≤ 2
    · exact rayBase _ _ _ _ _ hc hz
    refine rayStep hc (by omega) ?_
    intro u' v' w' z' b' lt shape
    exact ih _ (by exact lt.trans_eq hs) shape rfl

end

lemma rayS (n : ℕ) (hn : 1 ≤ n) : P (n+2,n+2,n+2,n,1,1,2) :=
  rayProof (b := 1) (by unfold rayShape; omega)

lemma rayL (n : ℕ) (hn : 1 ≤ n) : P (n+2,n+1,n+1,n,1,1,2) :=
  rayProof (b := 1) (by unfold rayShape; omega)

lemma rayE (n : ℕ) (hn : 2 ≤ n) : P (n+1,n+1,n,n,1,1,2) :=
  rayProof (b := 1) (by unfold rayShape; omega)

lemma rayW (n : ℕ) (hn : 2 ≤ n) : P (n+1,n,n+1,n,1,1,2) :=
  rayProof (b := 1) (by unfold rayShape; omega)

private lemma authorReply {h h' : Board} (i : Sq) (k : ℕ)
    (p : Lost h') (s : Safe h i k) (e : bite h i k = h') : ¬Lost h := by
  intro hl
  exact (lost_iff _).mp hl i k s (e.symm ▸ p)

/- The quadruple-omega example reported by Thomas on MathOverflow. -/
set_option maxHeartbeats 2000000 in
lemma author : Lost (fun i => ![![⊤,⊤,1],![⊤,⊤,1],![2,0,0]] i.1 i.2) := by
  apply (lost_iff _).mpr
  rintro ⟨i,j⟩ k hs
  fin_cases i <;> fin_cases j
  · have hk : k ≠ 0 := hs.2.resolve_left (by decide)
    rcases k with _|_|_|k
    · exact (hk rfl).elim
    · refine authorReply (1,1) 0 (tiny (1,1,1,0,1,0,1) (by decide))
        (by unfold Safe; decide) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> rfl
    · refine authorReply (0,1) 1 (tiny (2,1,2,1,1,1,2) (by decide))
        (by unfold Safe; decide) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> rfl
    · refine authorReply (1,1) (k+1) (rayS (k+1) (by omega)) ?_ ?_
      · simp +decide [Safe, bite]
        norm_cast
        omega
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> simp +decide [bite, asBoard] <;>
        norm_cast <;> omega
  · rcases k with _|_|k
    · refine authorReply (2,0) 0 twoEmptyT (by unfold Safe; decide) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> rfl
    · refine authorReply (0,0) 2 (tiny (2,1,2,1,1,1,2) (by decide))
        (by unfold Safe; decide) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> rfl
    · refine authorReply (0,0) (k+2+1) (rayW (k+2) (by omega)) ?_ ?_
      · simp +decide [Safe, bite]
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> simp +decide [bite, asBoard] <;>
        norm_cast
      omega
  · have hk : k = 0 := by simpa using hs.1
    subst k
    refine authorReply (1,0) 0 twoEmpty (by unfold Safe; decide) ?_
    funext ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> rfl
  · rcases k with _|_|k
    · refine authorReply (0,0) 2 (tiny (2,2,0,0,1,0,0) (by decide))
        (by unfold Safe; decide) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> rfl
    · refine authorReply (1,2) 0 twoSmall (by unfold Safe; decide) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> rfl
    · refine authorReply (0,0) (k+2+1) (rayE (k+2) (by omega)) ?_ ?_
      · simp +decide [Safe, bite]
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> simp +decide [bite, asBoard] <;>
        norm_cast
      omega
  · rcases k with _|k
    · refine authorReply (0,0) 1 (tiny (1,1,1,0,1,0,1) (by decide))
        (by unfold Safe; decide) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> rfl
    · refine authorReply (0,0) (k+1+2) (rayS (k+1) (by omega)) ?_ ?_
      · simp +decide [Safe, bite]
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> simp +decide [bite, asBoard] <;>
        norm_cast <;> omega
  · have hk : k = 0 := by simpa using hs.1
    subst k
    refine authorReply (1,0) 1 twoSmall (by unfold Safe; decide) ?_
    funext ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> rfl
  · have hk : k < 2 := by
      have hf := hs.1
      simp at hf
      omega
    interval_cases k
    · refine authorReply (0,1) 0 twoEmptyT (by unfold Safe; decide) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> rfl
    · refine authorReply (1,0) 2 twoLarge (by unfold Safe; decide) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> rfl
  · simpa using hs.1
  · simpa using hs.1
/- A common exclusive cutoff fails at every height at least three. More
generally, the four-column cutoff cannot dominate the three-column cutoff. -/
set_option maxHeartbeats 2200000 in
lemma same_failure (a b : ℕ) (ha : b ≤ a) (hb : 3 ≤ b) :
    ¬Rated (settings a b) original := by
  intro hp
  let t := bite original (1,1) (b-1)
  have top3 : (tops t).card = 3 := by
    have eq : tops t = {(0,0),(0,1),(1,0)} := by
      ext ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> simp +decide [tops,t,bite,original]
    rw [eq]
    decide
  have permit {w : Board} {i : Sq} {k : ℕ} (h : k < b) :
      allowed (settings a b) w i k := by
    intro _
    unfold settings
    split_ifs
    · exact ENat.natCast_lt_natCast.mpr (h.trans_le ha)
    · exact ENat.natCast_lt_natCast.mpr h
    · exact ENat.natCast_lt_top _
  -- Every reply inside the upper-left square erases the opening bite.
  have erased {i : Sq} {k : ℕ} (hi : i ≤ (1,1)) (hs : Safe t i k)
      (hc : allowed (settings a b) t i k) : ¬Rated (settings a b) (bite t i k) := by
    have inf : original i = ⊤ := by
      rcases i with ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hi (by decide)
    have bound : k < b := by
      by_cases e : (1,1) ≤ i
      · have hlt := hs.1
        simp only [t, bite, if_pos e, inf, min_eq_right le_top, ENat.natCast_lt_natCast] at hlt
        omega
      have hlt := hc (by simp only [t, bite, if_neg e, inf])
      simpa [settings, top3] using hlt
    have eq : bite t i k = bite original i k := by
      funext j
      by_cases h : (1,1) ≤ j
      · have le : (k : ℕ∞) ≤ ((b-1 : ℕ) : ℕ∞) := ENat.natCast_le_natCast.mpr (by omega)
        simp only [t, bite, if_pos (hi.trans h), if_pos h, min_assoc, min_eq_right le]
      · simp only [t, bite, if_neg h]
    rw [eq]
    exact (rated_iff _ _).mp hp i k
      ⟨by rw [inf]; exact ENat.natCast_lt_top _, hs.2⟩ (permit bound)
  have answer {u w : Board} (i : Sq) (k : ℕ) (hk : k < b)
      (p : Lost w) (lo : (tops w).card ≤ 2) (hs : Safe u i k) (eq : bite u i k = w) :
      ¬Rated (settings a b) u := by
    intro h
    apply (rated_iff _ _).mp h i k hs (permit hk)
    rw [eq]
    exact (rates_two w lo a b).mpr p
  apply (rated_iff _ _).mp hp (1,1) (b-1)
    ⟨ENat.natCast_lt_top _, Or.inl (by decide)⟩ (permit (by omega))
  change Rated _ t
  apply (rated_iff _ _).mpr
  rintro ⟨i,j⟩ k hs hc
  fin_cases i <;> fin_cases j
  all_goals first | exact erased (by decide) hs hc | skip
  all_goals have h := hs.1
  all_goals simp +decide [t, bite, original] at h
  -- The replies to the four outside bites are the original two-column replies.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/proofs/mo-229225.lean#L96-L99 (via LTS Wiki)
  · have hk : k = 0 := by omega
    subst k
    refine answer (1,0) 0 (by omega) twoEmpty (by decide +kernel)
      (by simp +decide [Safe,t,bite,original]) ?_
    funext ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> simp +decide [t,bite,original]
  · have hk : k = 0 := by omega
    subst k
    refine answer (1,0) 1 (by omega) twoSmall (by decide +kernel)
      (by simp +decide [Safe,t,bite,original]) ?_
    funext ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> simp +decide [t,bite,original]
    norm_cast
    omega
  · have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · refine answer (0,1) 0 (by omega) twoEmptyT (by decide +kernel)
        (by simp +decide [Safe,t,bite,original]) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> simp +decide [t,bite,original]
    · refine answer (1,0) 2 (by omega) twoLarge (by decide +kernel)
        (by simp +decide [Safe,t,bite,original]) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> simp +decide [t,bite,original] <;> norm_cast <;> omega
/- In the other direction, two extra levels always suffice for this board. -/
set_option maxHeartbeats 1200000 in
lemma separated_success (a b : ℕ) (ha : 3 ≤ a) (hb : a+2 ≤ b) :
    Rated (settings a b) original := by
  have four : (tops original).card = 4 := by decide +kernel
  have low (i : Sq) (k : ℕ) (hk : Safe original i k)
      (le : ((tops original).filter fun j => ¬i ≤ j).card ≤ 2) :
      ¬Rated (settings a b) (bite original i k) := by
    have sub : tops (bite original i k) ⊆ (tops original).filter (fun j => ¬i ≤ j) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨rates_subset hk hj, fun he => ?_⟩
      have eq := (Finset.mem_filter.mp hj).2
      simp [bite,he] at eq
    rw [rates_two _ ((Finset.card_le_card sub).trans le)]
    exact (lost_iff _).mp author i k hk
  have short {h p : Board} (i : Sq) (k : ℕ) (ka : k < a)
      (hp : Lost p) (hc : (tops p).card ≤ 2) (s : Safe h i k)
      (eq : bite h i k = p) : ¬Rated (settings a b) h := by
    intro hl
    apply (rated_iff _ _).mp hl i k s
    · intro _
      unfold settings
      split_ifs <;> simp <;> omega
    rw [eq]
    exact (rates_two p hc a b).mpr hp
  apply (rated_iff _ _).mpr
  rintro ⟨i,j⟩ k hs hu
  fin_cases i <;> fin_cases j
  · exact low _ k hs (by decide +kernel)
  · exact low _ k hs (by decide +kernel)
  · have hk : k = 0 := by simpa [original] using hs.1
    subst k
    refine short (1,0) 0 (by omega) twoEmpty (by decide +kernel) (by unfold Safe; decide +kernel) ?_
    funext ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> rfl
  · exact low _ k hs (by decide +kernel)
  · have hi := hu rfl
    simp [settings,four] at hi
    have card := rates_drop hs rfl
    have resp (m : ℕ) (hm : 0 < m) (hn : m < b) {r : Row} (p : P r)
        (eq : bite (bite original (1,1) k) 0 m = asBoard r) :
        ¬Rated (settings a b) (bite original (1,1) k) := by
      intro hl
      have less : (tops (bite original (1,1) k)).card ≠ 4 := by
        exact ne_of_lt (card.trans_eq four)
      have hsafe : Safe (bite original (1,1) k) 0 m := ⟨ENat.natCast_lt_top _, Or.inr hm.ne'⟩
      apply (rated_iff _ _).mp hl 0 m hsafe
      · simp [allowed,settings,less]
        split <;> simp [hn]
      rw [eq]
      have hc : (tops (asBoard r)).card ≤ 2 := by
        have h0 : tops (asBoard r) = ∅ := by
          ext ⟨x,y⟩
          rcases r with ⟨u,v,w,z,c,d,e⟩
          fin_cases x <;> fin_cases y <;> simp [tops,asBoard]
        simp [h0]
      exact (rates_two _ hc a b).mpr p
    rcases k with _|k
    · refine resp 1 (by decide) (by omega) (tiny (1,1,1,0,1,0,1) (by decide)) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> rfl
    · refine resp (k+1+2) (by omega) (by omega) (rayS (k+1) (by omega)) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> simp +decide [bite,original,asBoard] <;>
        norm_cast <;> omega
  · have hk : k = 0 := by simpa [original] using hs.1
    subst k
    refine short (1,0) 1 (by omega) twoSmall (by decide +kernel) (by unfold Safe; decide +kernel) ?_
    funext ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> rfl
  · have hk : k < 2 := by
      have hf := hs.1
      simp [original] at hf
      omega
    interval_cases k
    · refine short (0,1) 0 (by omega) twoEmptyT (by decide +kernel) (by unfold Safe; decide +kernel) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> rfl
    · refine short (1,0) 2 (by omega) twoLarge (by decide +kernel) (by unfold Safe; decide +kernel) ?_
      funext ⟨x,y⟩
      fin_cases x <;> fin_cases y <;> rfl
  · simpa [original] using hs.1
  · simpa [original] using hs.1


lemma diagonal_obstruction (a : ℕ) (ha : 3 ≤ a) :
    sieve a a original = false ∧ sieve a (a+2) original = true := by
  have h : Antitone original :=
    (show ∀ i j : Sq, i ≤ j → original j ≤ original i by decide +kernel)
  have n : (tops original).card ≤ 4 := by decide +kernel
  refine ⟨?_, (sieve_iff _ _ _ h n).mpr (separated_success _ _ ha le_rfl)⟩
  exact Bool.eq_false_iff.mpr (fun p => same_failure a a le_rfl ha ((sieve_iff _ _ _ h n).mp p))


open Filter

lemma finite_sieve (h : Board) (hm : Antitone h) (hc : (tops h).card ≤ 2) (a b : ℕ) :
    sieve a b h = true ↔ Lost h :=
  (sieve_iff a b h hm (by omega)).trans (rates_two h hc a b)

lemma triple_sieve (h : Board) (hm : Antitone h) (hc : (tops h).card ≤ 3) (a : ℕ) :
    ∀ᶠ b : ℕ in atTop, (sieve a b h = true ↔ Lost h) := by
  filter_upwards [rates_three h hc a] with b hb
  exact (sieve_iff a b h hm (by omega)).trans hb

lemma four_sieve (h : Board) (hq : qt h) :
    ∀ᶠ a : ℕ in atTop, ∀ᶠ b : ℕ in atTop, (sieve a b h = true ↔ Lost h) := by
  filter_upwards [rates h hq.2.le] with a ha
  filter_upwards [ha] with b hb
  exact (sieve_iff a b h hq.1 hq.2.le).trans hb

lemma identify (h : Board) (hq : qt h) :
    Lost h ↔ ∀ᶠ a : ℕ in atTop, ∀ᶠ b : ℕ in atTop, sieve a b h = true := by
  constructor
  · intro p
    filter_upwards [four_sieve h hq] with a ha
    filter_upwards [ha] with b hb
    exact hb.mpr p
  · intro p
    obtain ⟨a,ha,hp⟩ := ((four_sieve h hq).and p).exists
    obtain ⟨b,hb,hp'⟩ := (ha.and hp).exists
    exact hb.mp hp'

lemma other_board : ∃ h, qt h ∧ h ≠ original ∧ Lost h := by
  refine ⟨fun i => original i.swap, ⟨?_, ?_⟩, ?_, (transpose original).mpr author⟩
  · exact (show ∀ x y : Sq, x ≤ y → original y.swap ≤ original x.swap by decide +kernel)
  · decide +kernel
  · intro eq
    exact (show original (2,0) ≠ original (0,2) by decide) (congrFun eq (0,2))

end OMA.S_mo_357803

open OMA.S_mo_357803

theorem OMA.solution : type_of% @OMA.S_mo_357803.main := by
  refine ⟨author, other_board, ?_, four_sieve⟩
  ext h
  exact and_congr_right fun hq => and_congr_right fun _ => identify h hq
