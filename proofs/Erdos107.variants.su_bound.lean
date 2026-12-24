import FormalConjectures.ErdosProblems.«107»
import Mathlib.Data.Nat.Choose.Sum

/-!
Suk's upper bound for the Erdős–Szekeres function. Count cups and caps to
find large separated parts. In each block, order points by containment in
triangles with a common base. Caps from antichains control the width.
Sorting a chain by height above the base lets the cup–cap bound control
its length, since opposite arcs in neighboring chains form convex polygons.
-/

open Finset Filter Asymptotics EuclideanGeometry
open scoped Classical

namespace OMA.SuBound

private abbrev Point := EuclideanSpace ℝ (Fin 2)
private abbrev Form := Point →ₗ[ℝ] ℝ

private def area (x y : Point → ℝ) (a b c : Point) : ℝ :=
  (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)

private lemma area_cycle (x y : Point → ℝ) (a b c : Point) :
    area x y b c a = area x y a b c := by unfold area; ring

private lemma area_swap (x y : Point → ℝ) (a b c : Point) :
    area x y b a c = -area x y a b c := by unfold area; ring

private lemma area_swap_tail (x y : Point → ℝ) (a b c : Point) :
    area x y a c b = -area x y a b c := by unfold area; ring

private lemma area_rev (x y : Point → ℝ) (a b c : Point) :
    area x y c b a = -area x y a b c := by unfold area; ring

private lemma area_flip (x y : Point → ℝ) (a b c : Point) :
    area x (-y) a b c = -area x y a b c := by simp only [area, Pi.neg_apply]; ring

private lemma area_revKey (x y : Point → ℝ) (a b c : Point) :
    area (-x) y a b c = area x y c b a := by simp only [area, Pi.neg_apply]; ring

private def Cap (x y : Point → ℝ) (S : Finset Point) : Prop :=
  ∀ ⦃a b c⦄, a ∈ S → b ∈ S → c ∈ S → x a < x b → x b < x c → area x y a b c < 0

private lemma Cap.mono {x y : Point → ℝ} {S T : Finset Point}
    (h : Cap x y S) (hTS : T ⊆ S) : Cap x y T :=
  fun {_ _ _} ha hb hc => h (hTS ha) (hTS hb) (hTS hc)

private def HasCap (x y : Point → ℝ) (S : Finset Point) (n : ℕ) : Prop :=
  ∃ T ⊆ S, T.card = n ∧ Cap x y T

private def General (x y : Point → ℝ) (S : Finset Point) : Prop :=
  Set.InjOn x (S : Set Point) ∧
    ∀ ⦃a b c⦄, a ∈ S → b ∈ S → c ∈ S → a ≠ b → b ≠ c → a ≠ c → area x y a b c ≠ 0

private lemma General.mono {x y : Point → ℝ} {S T : Finset Point}
    (h : General x y S) (hTS : T ⊆ S) : General x y T :=
  ⟨h.1.mono hTS, fun {_ _ _} ha hb hc => h.2 (hTS ha) (hTS hb) (hTS hc)⟩

private lemma General.flip {x y : Point → ℝ} {S : Finset Point} (h : General x y S) :
    General x (-y) S :=
  ⟨h.1, fun {_ _ _} ha hb hc h₁ h₂ h₃ => by rw [area_flip]; exact neg_ne_zero.mpr (h.2 ha hb hc h₁ h₂ h₃)⟩

private lemma HasCap.mono {x y : Point → ℝ} {S T : Finset Point} {n : ℕ}
    (h : HasCap x y T n) (hTS : T ⊆ S) : HasCap x y S n := by
  obtain ⟨A, hA, hep, hc⟩ := h
  exact ⟨A, hA.trans hTS, hep, hc⟩

private lemma quad {x y : Point → ℝ} {a b c d : Point}
    (hab : x a < x b) (hbc : x b < x c) (hcd : x c < x d)
    (h₁ : area x y a b c < 0) (h₂ : area x y b c d < 0) :
    area x y a b d < 0 ∧ area x y a c d < 0 := by
  have e₁ : (x c - x b) * area x y a b d =
      (x d - x b) * area x y a b c + (x b - x a) * area x y b c d := by unfold area; ring
  have e₂ : (x c - x b) * area x y a c d =
      (x d - x c) * area x y a b c + (x c - x a) * area x y b c d := by unfold area; ring
  constructor <;> apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hbc)).mp <;> rw [mul_zero]
  · rw [e₁]
    exact add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr (hbc.trans hcd)) h₁)
      (mul_neg_of_pos_of_neg (sub_pos.mpr hab) h₂)
  · rw [e₂]
    exact add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hcd) h₁)
      (mul_neg_of_pos_of_neg (sub_pos.mpr (hab.trans hbc)) h₂)

private def Ends (x : Point → ℝ) (S : Finset Point) (a b : Point) : Prop :=
  a ∈ S ∧ b ∈ S ∧ x a < x b ∧ ∀ p ∈ S, p ≠ b → x p ≤ x a

private lemma ends_exists {x : Point → ℝ} {S : Finset Point}
    (hx : Set.InjOn x (S : Set Point)) (hn : 2 ≤ S.card) : ∃ a b, Ends x S a b := by
  obtain ⟨b, hb, hbmax⟩ := S.exists_max_image x (card_pos.mp (by omega))
  obtain ⟨a, ha, hamax⟩ := (S.erase b).exists_max_image x
    (card_pos.mp (by rw [card_erase_of_mem hb]; omega))
  have h := mem_erase.mp ha
  exact ⟨a, b, h.2, hb, (hbmax _ h.2).lt_of_ne (fun e => h.1 (hx h.2 hb e)),
    fun p hp hpb => hamax p (mem_erase.mpr ⟨hpb, hp⟩)⟩

private lemma cap_extend {x y : Point → ℝ} {S : Finset Point} {a b c : Point}
    (hx : Set.InjOn x (S : Set Point)) (hS : Cap x y S) (he : Ends x S a b)
    (hbc : x b < x c) (habc : area x y a b c < 0) : Cap x y (insert c S) := by
  obtain ⟨ha, hb, hab, he⟩ := he
  have hmax p (hp : p ∈ S) : x p ≤ x b := by
    by_cases e : p = b
    · simp [e]
    · exact (he p hp e).trans hab.le
  have hpast p (hp : p ∈ S) (hpa : p ≠ a) (hpb : p ≠ b) : x p < x a :=
    (he p hp hpb).lt_of_ne (fun e => hpa (hx hp ha e))
  have hbnd p (hp : p ∈ S) (hpb : p ≠ b) : area x y p b c < 0 := by
    by_cases hpa : p = a
    · simpa [hpa] using habc
    · have h := hpast p hp hpa hpb
      exact (quad h hab hbc (hS hp ha hb h hab) habc).2
  intro p q r hp hq hr hpq hqr
  have below {p q} (hp : p ∈ insert c S) (hq : q ∈ insert c S) (h : x p < x q) : p ∈ S := by
    rcases mem_insert.mp hp with rfl | h
    · rcases mem_insert.mp hq with rfl | hq
      · exact h.false.elim
      · linarith [hmax _ hq]
    · exact h
  have hpS := below hp hq hpq
  have hqS := below hq hr hqr
  rcases mem_insert.mp hr with rfl | hr
  · by_cases hqb : q = b
    · subst q
      exact hbnd p hpS (ne_of_apply_ne x hpq.ne)
    · have hqb' := (hmax q hqS).lt_of_ne (fun e => hqb (hx hqS hb e))
      exact (quad hpq hqb' hbc (hS hpS hqS hb hpq hqb') (hbnd q hqS hqb)).1
  · exact hS hpS hqS hr hpq hqr

private lemma cap_revKey {x y : Point → ℝ} {S : Finset Point} (h : Cap x y S) :
    Cap (-x) y S := by
  intro a b c ha hb hc hab hbc
  rw [area_revKey]
  simp only [Pi.neg_apply, neg_lt_neg_iff] at hab hbc
  exact h hc hb ha hbc hab

private lemma has_two (x y : Point → ℝ) {S : Finset Point} (h : 1 < S.card) :
    HasCap x y S 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h
  refine ⟨{a, b}, insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩, by simp [hab], ?_⟩
  intro p q r hp hq hr hpq hqr
  simp only [mem_insert, mem_singleton] at hp hq hr
  grind

private theorem cup_cap {x y : Point → ℝ} {S : Finset Point} (h : General x y S)
    (s t : ℕ) (hc : ¬ HasCap x (-y) S (s + 2)) (hd : ¬ HasCap x y S (t + 2)) :
    S.card ≤ (s + t).choose t := by
  induction s generalizing t S with
  | zero =>
    simpa using (le_of_not_gt fun hn => hc (has_two x (-y) hn))
  | succ s ih =>
    induction t generalizing S with
    | zero => simpa using (le_of_not_gt fun hn => hd (has_two x y hn))
    | succ t jt =>
      let E b := ∃ A ⊆ S, A.card = s + 2 ∧ Cap x (-y) A ∧ ∃ a, Ends x A a b
      let I := S.filter E
      let J := S.filter fun p => ¬ E p
      have hI : I ⊆ S := filter_subset _ _
      have hJ : J ⊆ S := filter_subset _ _
      have hx : Set.InjOn (-x) (S : Set Point) :=
        fun _ hp _ hq e => h.1 hp hq (neg_injective e)
      have hJcup : ¬ HasCap x (-y) J (s + 2) := by
        rintro ⟨A, hA, hAc, hcap⟩
        obtain ⟨a, b, he⟩ := ends_exists (h.1.mono (hA.trans hJ)) (by omega)
        exact (mem_filter.mp (hA he.2.1)).2 ⟨A, hA.trans hJ, hAc, hcap, a, he⟩
      have hIcap : ¬ HasCap x y I (t + 2) := by
        rintro ⟨B, hB, hBc, hcap⟩
        have hBS := hB.trans hI
        obtain ⟨q, p, hep⟩ := ends_exists (hx.mono hBS) (by omega)
        obtain ⟨A, hA, hAc, hcup, a, hea⟩ := (mem_filter.mp (hB hep.2.1)).2
        have hpq : x p < x q := neg_lt_neg_iff.mp hep.2.2.1
        have hqS := hI (hB hep.1)
        have haS := hA hea.1
        have hpS := hA hea.2.1
        have hA' : q ∉ A := fun hq => by
          have hqa := hea.2.2.2 _ hq (ne_of_apply_ne x hpq.ne')
          linarith [hea.2.2.1]
        have hB' : a ∉ B := fun ha => by
          have xaq := hep.2.2.2 _ ha (ne_of_apply_ne x hea.2.2.1.ne)
          simp only [Pi.neg_apply] at xaq
          linarith [hea.2.2.1]
        have hap := hea.2.2.1
        rcases lt_or_gt_of_ne (h.2 haS hpS hqS (ne_of_apply_ne x hap.ne)
          (ne_of_apply_ne x hpq.ne) (ne_of_apply_ne x (hap.trans hpq).ne)) with hn | hp
        · apply hd
          have hr : area (-x) y q p a < 0 := by rwa [area_revKey]
          have hnew := cap_revKey (cap_extend (hx.mono hBS)
            (cap_revKey hcap) hep (neg_lt_neg_iff.mpr hap) hr)
          refine ⟨insert a B, insert_subset_iff.mpr ⟨haS, hB.trans hI⟩, ?_, ?_⟩
          · rw [card_insert_of_notMem hB', hBc]
          · simpa only [neg_neg] using hnew
        · apply hc
          refine ⟨insert q A, insert_subset_iff.mpr ⟨hqS, hA⟩, ?_,
            cap_extend (h.1.mono hA) hcup hea hpq (by rw [area_flip]; linarith)⟩
          rw [card_insert_of_notMem hA', hAc]
      have hi := jt (h.mono hI) (fun e => hc (e.mono hI)) hIcap
      have hj := ih (h.mono hJ) (t + 1) hJcup (fun e => hd (e.mono hJ))
      have hsum := card_filter_add_card_filter_not (s := S) E
      have heq : s + 1 + (t + 1) = (s + (t + 1)) + 1 := by omega
      rw [show s + 1 + t = s + (t + 1) by omega] at hi
      rw [heq, Nat.choose_succ_succ]
      exact hsum ▸ Nat.add_le_add hi hj

private lemma enumerate {x : Point → ℝ} {S : Finset Point} {d : ℕ}
    (hx : Set.InjOn x (S : Set Point)) (hd : S.card = d) :
    ∃ f : Fin d → Point, StrictMono (x ∘ f) ∧ univ.image f = S := by
  have he : (S.image x).card = d := (card_image_of_injOn hx).trans hd
  let g := (S.image x).orderEmbOfFin he
  have hm i := mem_image.mp (orderEmbOfFin_mem _ he i)
  choose f hf heq using hm
  have hf' : x ∘ f = g := funext heq
  have hmono : StrictMono (x ∘ f) := hf' ▸ g.strictMono
  refine ⟨f, hmono, eq_of_subset_of_card_le ?_ ?_⟩
  · rintro p hp
    obtain ⟨i, -, rfl⟩ := mem_image.mp hp
    exact hf i
  · rw [card_image_of_injective _ (Function.Injective.of_comp hmono.injective)]
    simp [hd]

private def line (x y : Form) (a b : Point) : Form :=
  (x b - x a) • y - (y b - y a) • x

private lemma area_line (x y : Form) (a b c : Point) :
    area x y a b c = line x y a b c - line x y a b a := by
  simp only [line, area, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma rotate_cap {x y : Point → ℝ} {l r : List Point}
    (h : (l ++ r).Triplewise (fun a b c => area x y a b c < 0)) :
    (r ++ l).Triplewise (fun a b c => area x y a b c < 0) := by
  obtain ⟨hl, hr, hlr, hrl⟩ := List.triplewise_append.mp h
  refine List.triplewise_append.mpr ⟨hr, hl, fun a ha => (hrl a ha).imp ?_,
    fun a ha => (hlr a ha).imp ?_⟩
  · intro b c h
    rwa [area_cycle x y a b c] at h
  · intro b c h
    rwa [area_cycle x y a b c]

private lemma polygon (x y : Form) {l : List Point}
    (hl : 3 ≤ l.length) (h : l.Triplewise (fun a b c => area x y a b c < 0)) :
    ConvexIndep (l.toFinset : Set Point) := by
  intro p hp hpHull
  obtain ⟨u, v, e⟩ := List.append_of_mem (List.mem_toFinset.mp hp)
  have hrot : (p :: (v ++ u)).Triplewise (fun a b c => area x y a b c < 0) :=
    rotate_cap (l := u) (r := p :: v) (by rwa [← e])
  have hlen : 2 ≤ (v ++ u).length := by rw [e] at hl; simp at hl ⊢; omega
  cases ht : v ++ u with
  | nil => simp [ht] at hlen
  | cons b w =>
    rcases w.eq_nil_or_concat' with hw | ⟨mid, c, hw⟩
    · simp [ht, hw] at hlen
    rw [ht, hw] at hrot
    let f := line x y b c
    have ha := (List.triplewise_cons.mp hrot).1
    have hneg : area x y b c p < 0 := by
      rw [area_cycle x y p b c]
      exact (List.pairwise_cons.mp ha).1 c (by simp)
    have hsub : (l.toFinset : Set Point) \ {p} ⊆ {q | f p < f q} := by
      intro q hq
      have hq' : q ∈ p :: (v ++ u) := by
        simpa [e, or_left_comm, or_comm, or_assoc] using List.mem_toFinset.mp hq.1
      rw [ht, hw] at hq'
      have hnon : 0 ≤ area x y b c q := by
        rcases List.mem_cons.mp hq' with rfl | hq'
        · exact (hq.2 rfl).elim
        rcases List.mem_cons.mp hq' with rfl | hq'
        · simp [area]
        rcases List.mem_append.mp hq' with hq' | hq'
        · have hpair := (List.triplewise_cons.mp (List.triplewise_cons.mp hrot).2).1
          have ht := (List.pairwise_append.mp hpair).2.2 q hq' c (by simp)
          rw [area_swap_tail]
          linarith
        · obtain rfl := List.mem_singleton.mp hq'
          simp [area, mul_comm]
      rw [area_line] at hneg hnon
      change f p < f q
      linarith
    exact (lt_irrefl (f p)) (convexHull_min hsub (convex_halfSpace_gt f.isLinear _) hpHull)

private lemma gon_of_subset {S T : Finset Point} {n : ℕ} (hTS : T ⊆ S)
    (hn : n ≤ T.card) (hT : ConvexIndep (T : Set Point)) :
    HasConvexNGon n (S : Set Point) := by
  obtain ⟨U, hU, hc⟩ := exists_subset_card_eq hn
  exact ⟨U, hc, hU.trans hTS, fun p hp hh =>
    hT p (hU hp) (convexHull_mono (Set.sdiff_subset_sdiff_left hU) hh)⟩

private lemma sorted_list {key : Point → ℝ} {A : Finset Point}
    (hx : Set.InjOn key (A : Set Point)) :
    ∃ l : List Point, l.toFinset = A ∧ l.length = A.card ∧ l.Pairwise (fun p q => key p < key q) := by
  obtain ⟨f, hs, hf⟩ := enumerate hx rfl
  refine ⟨List.ofFn f, ?_, by simp, List.pairwise_iff_getElem.mpr ?_⟩
  · calc
      _ = univ.image f := by
        ext p
        simp only [List.mem_toFinset, List.mem_ofFn, mem_image, mem_univ, true_and]
      _ = A := hf
  · intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hs (Fin.mk_lt_mk.mpr hij)

private lemma triple_of_sorted {key : Point → ℝ} {l : List Point} {r : Point → Point → Point → Prop}
    (h : l.Pairwise (fun p q => key p < key q))
    (hr : ∀ ⦃a b c⦄, a ∈ l → b ∈ l → c ∈ l → key a < key b → key b < key c → r a b c) :
    l.Triplewise r := by
  apply List.triplewise_iff_getElem.mpr
  intro i j k hij hjk hk
  have hlt := List.pairwise_iff_getElem.mp h
  exact hr (List.getElem_mem _) (List.getElem_mem _) (List.getElem_mem _)
    (hlt i j (by omega) (by omega) hij) (hlt j k (by omega) hk hjk)

private lemma cap_gon {x y : Form} {S T : Finset Point} {n : ℕ}
    (hx : Set.InjOn x (T : Set Point)) (hn : 3 ≤ n) (hT : T ⊆ S) (hc : n ≤ T.card)
    (hcap : Cap x y T) : HasConvexNGon n (S : Set Point) := by
  obtain ⟨l, hl, he, hs⟩ := sorted_list hx
  have hm p (hp : p ∈ l) : p ∈ T := hl ▸ List.mem_toFinset.mpr hp
  have ht := triple_of_sorted hs (fun {_ _ _} ha hb hc => hcap (hm _ ha) (hm _ hb) (hm _ hc))
  exact gon_of_subset hT hc (hl ▸ polygon x y (he ▸ hn.trans hc) ht)

private lemma dense_subsets {α : Type*} {X : Finset α} {d m : ℕ}
    (hd : d ≤ m) (hm : m ≤ X.card) (good : Finset α → Prop) [DecidablePred good]
    (hit : ∀ T ⊆ X, T.card = m → ∃ U ⊆ T, U.card = d ∧ good U) :
    X.card.choose d ≤ ((X.powersetCard d).filter good).card * m.choose d := by
  let G := (X.powersetCard d).filter good
  have h : (X.powersetCard m).card * 1 ≤ G.card * (X.card - d).choose (m - d) := by
    apply card_mul_le_card_mul (fun T U : Finset α => U ⊆ T)
    · intro T hT
      obtain ⟨hTX, hTm⟩ := mem_powersetCard.mp hT
      obtain ⟨U, hUT, hUd, hU⟩ := hit T hTX hTm
      exact card_pos.mpr ⟨U, mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hUT.trans hTX, hUd⟩, hU⟩, hUT⟩⟩
    · intro U hU
      obtain ⟨hUX, hUd⟩ := mem_powersetCard.mp (mem_filter.mp hU).1
      exact (card_filter_powersetCard_subset U X m hUX (hUd ▸ hd)).trans_le (by rw [hUd])
  rw [card_powersetCard, mul_one] at h
  have hc := Nat.mul_le_mul_right (m.choose d) h
  rw [Nat.choose_mul hd] at hc
  exact Nat.le_of_mul_le_mul_right
    (by simpa only [mul_right_comm G.card] using hc)
    (Nat.choose_pos (by omega : m - d ≤ X.card - d))

private lemma pow_le_choose_mul {N d : ℕ} (h : 2 * d ≤ N) :
    N ^ d ≤ (2 ^ d * d.factorial) * N.choose d := by
  calc
    _ ≤ (2 * (N + 1 - d)) ^ d := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ d * (N + 1 - d) ^ d := mul_pow ..
    _ ≤ 2 ^ d * N.descFactorial d := Nat.mul_le_mul_left _ (N.pow_sub_le_descFactorial d)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]

private def grid {M K : ℕ} (r : Fin M) (j : Fin K) : Fin (M * K) := finProdFinEquiv (r, j)

private lemma grid_val {M K : ℕ} (r : Fin M) (j : Fin K) :
    (grid r j).val = j.val + K * r.val := rfl

private noncomputable def anchors {k : ℕ} (a b : Fin k → Point) : Finset Point :=
  univ.image a ∪ univ.image b

private def Pocket {k : ℕ} (x y : Point → ℝ) (a b : Fin k → Point) (i : Fin k) (p : Point) : Prop :=
  x (b i) < x p ∧ (∀ j, i < j → x p < x (a j)) ∧ Cap x y (insert p (anchors a b))

private lemma pocket_turn {k : ℕ} {x y : Point → ℝ} {a b : Fin k → Point}
    (hab : ∀ i, x (a i) < x (b i)) {i j l : Fin k} (hij : i < j) (hjl : j < l)
    {p q r : Point} (hp : Pocket x y a b i p) (hq : Pocket x y a b j q)
    (hr : Pocket x y a b l r) : area x y p q r < 0 := by
  have ha {t : Point} i : a i ∈ insert t (anchors a b) :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  have hb {t : Point} i : b i ∈ insert t (anchors a b) :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have pt {t : Point} : t ∈ insert t (anchors a b) := mem_insert_self ..
  have h₁ := hp.2.1 j hij
  have h₂ := hq.2.1 l hjl
  have hL := (quad h₁ (hab j) hq.1 (hp.2.2 pt (ha j) (hb j) h₁ (hab j))
    (hq.2.2 (ha j) (hb j) pt (hab j) hq.1)).2
  have hM := (quad (h₁.trans (hab j)) hq.1 h₂ hL (hq.2.2 (hb j) pt (ha l) hq.1 h₂)).2
  have hR := (quad h₂ (hab l) hr.1 (hq.2.2 pt (ha l) (hb l) h₂ (hab l))
    (hr.2.2 (ha l) (hb l) pt (hab l) hr.1)).1
  exact (quad ((h₁.trans (hab j)).trans hq.1) h₂ ((hab l).trans hr.1) hM hR).1

private structure Parts (x y : Point → ℝ) (X : Finset Point) (k L : ℕ) where
  part : Fin k → Finset Point
  sub : ∀ i, part i ⊆ X
  large : ∀ i, L < (part i).card
  sep : ∀ ⦃i j⦄, i < j → ∀ ⦃p q⦄, p ∈ part i → q ∈ part j → x p < x q
  turn : ∀ ⦃i j l⦄, i < j → j < l → ∀ ⦃p q r⦄,
    p ∈ part i → q ∈ part j → r ∈ part l → area x y p q r < 0

private def reflect (y : Point → ℝ) (u : Bool) := if u then y else -y

/-- Fix the two anchors in each row of a densely occurring cap. Each moving
point is then constrained only by the anchors and can vary independently. -/
private theorem large_parts (k : ℕ) (hk : 0 < k) :
    ∃ D : ℕ, 0 < D ∧ ∀ {x y : Point → ℝ} {X : Finset Point} {L : ℕ},
      General x y X → D * (L + 1) ≤ X.card →
      ∃ u : Bool, Nonempty (Parts x (reflect y u) X k L) := by
  let d := k * 3
  let m := (d - 2 + (d - 2)).choose (d - 2) + 2 * d + 1
  let C := 2 ^ d * d.factorial * m.choose d
  let D := m + 2 * C
  have hd : 2 * d < m := by dsimp [m]; omega
  have hd2 : 2 ≤ d := by dsimp [d]; omega
  have hD : 0 < D := by dsimp [D]; omega
  refine ⟨D, hD, fun {x y X L} hgen hN => ?_⟩
  have hbound : D * L < X.card :=
    (Nat.mul_lt_mul_of_pos_left (show L < L + 1 by omega) hD).trans_le hN
  have hbig : 2 * C * L < X.card := (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans_lt hbound
  have hm : m ≤ X.card := (Nat.le_add_right _ _).trans
    ((Nat.le_mul_of_pos_right D (by omega : 0 < L + 1)).trans hN)
  let good (T : Finset Point) := ∃ u, Cap x (reflect y u) T
  let G := (X.powersetCard d).filter good
  have hit T (hTX : T ⊆ X) (hT : T.card = m) : ∃ U ⊆ T, U.card = d ∧ good U := by
    by_contra! no
    have absent u : ¬ HasCap x (reflect y u) T (d - 2 + 2) :=
      fun ⟨U, hU, hUc, hcap⟩ => no U hU (by omega) ⟨u, hcap⟩
    have h := cup_cap (hgen.mono hTX) (d - 2) (d - 2) (absent false) (absent true)
    rw [hT] at h
    dsimp [m] at h
    omega
  have hcount : X.card ^ d ≤ G.card * C := by
    calc
      _ ≤ (2 ^ d * d.factorial) * X.card.choose d := pow_le_choose_mul (hd.le.trans hm)
      _ ≤ (2 ^ d * d.factorial) * (G.card * m.choose d) :=
        Nat.mul_le_mul_left _ (dense_subsets (by omega) hm good hit)
      _ = _ := by dsimp [C]; ac_rfl
  have hT (g : ↑G) := mem_powersetCard.mp (mem_filter.mp g.property).1
  choose e hmono him using fun g : ↑G => enumerate (hgen.1.mono (hT g).1) (hT g).2
  choose u hu using fun g : ↑G => (mem_filter.mp g.property).2
  let a (g : ↑G) i := e g (grid i 0)
  let b (g : ↑G) i := e g (grid i 1)
  let p (g : ↑G) i := e g (grid i 2)
  let code (g : ↑G) := (u g, a g, b g)
  let Q := Fintype.piFinset (fun _ : Fin k => X)
  let A := (univ : Finset Bool) ×ˢ (Q ×ˢ Q)
  let R (v : Bool × (Fin k → Point) × (Fin k → Point)) i :=
    X.filter (Pocket x (reflect y v.1) v.2.1 v.2.2 i)
  have hem (g : ↑G) (i : Fin d) : e g i ∈ (g : Finset Point) :=
    him g ▸ mem_image_of_mem _ (mem_univ i)
  have hlt (g : ↑G) {i j : Fin d} (h : i.val < j.val) : x (e g i) < x (e g j) := hmono g h
  have hcode (g : ↑G) (_ : g ∈ G.attach) : code g ∈ A := by
    exact mem_product.mpr ⟨mem_univ _, mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun i => (hT g).1 (hem g _),
        Fintype.mem_piFinset.mpr fun i => (hT g).1 (hem g _)⟩⟩
  have hregion (g : ↑G) (_ : g ∈ G.attach) (i : Fin k) : p g i ∈ R (code g) i := by
    refine mem_filter.mpr ⟨(hT g).1 (hem g _), hlt g (by simp only [grid_val]; omega),
      fun j hj => hlt g (by simp only [grid_val]; omega), (hu g).mono ?_⟩
    apply insert_subset_iff.mpr
    refine ⟨hem g _, union_subset ?_ ?_⟩
    all_goals
      intro z hz
      obtain ⟨j, -, rfl⟩ := mem_image.mp hz
      exact hem g _
  have hinj (g : ↑G) (_ : g ∈ G.attach) (v : ↑G) (_ : v ∈ G.attach)
      (hv : code g = code v) (hp : p g = p v) : g = v := by
    simp only [code, Prod.mk.injEq] at hv
    have ef : e g = e v := by
      funext n
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective n
      change e g (grid i j) = e v (grid i j)
      fin_cases j
      · exact congrFun hv.2.1 i
      · exact congrFun hv.2.2 i
      · exact congrFun hp i
    exact Subtype.ext ((him g).symm.trans (ef ▸ him v))
  have hsize : A.card * (L * X.card ^ (k - 1)) < G.attach.card := by
    rw [card_attach]
    by_contra! hc
    have he : k + k + (k - 1) + 1 = d := by dsimp [d]; omega
    have hA : A.card = 2 * X.card ^ (k + k) := by simp [A, Q, pow_add]
    have hpos : 0 < X.card := by omega
    apply (not_lt_of_ge (hcount.trans (Nat.mul_le_mul_right C hc)))
    rw [hA]
    calc
      _ = (2 * C * L) * (X.card ^ (k + k) * X.card ^ (k - 1)) := by ac_rfl
      _ < X.card * (X.card ^ (k + k) * X.card ^ (k - 1)) :=
        Nat.mul_lt_mul_of_pos_right hbig (mul_pos (pow_pos hpos _) (pow_pos hpos _))
      _ = _ := by rw [← pow_add, ← pow_succ', he]
  obtain ⟨v, _, hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hcode hsize
  let F := G.attach.filter fun g => code g = v
  change L * X.card ^ (k - 1) < F.card at hv
  obtain ⟨g, hg⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hv)
  have eg := (mem_filter.mp hg).2
  have hlarge (i : Fin k) : L < (R (code g) i).card := by
    rw [eg]
    by_contra! hsmall
    have hF : F.card ≤ (Fintype.piFinset (R v)).card := by
      apply card_le_card_of_injOn p
      · intro u hu
        obtain ⟨hu, eu⟩ := mem_filter.mp hu
        exact Fintype.mem_piFinset.mpr fun j => eu ▸ hregion u hu j
      · intro u hu w hw e
        obtain ⟨hu, eu⟩ := mem_filter.mp hu
        obtain ⟨hw, ew⟩ := mem_filter.mp hw
        exact hinj u hu w hw (eu.trans ew.symm) e
    apply (not_le_of_gt hv) (hF.trans ?_)
    rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i)]
    refine Nat.mul_le_mul hsmall ((prod_le_prod' (g := fun _ => X.card) fun j _ =>
      card_le_card (filter_subset _ _)).trans_eq ?_)
    simp [prod_const, card_erase_of_mem]
  let P := R (code g)
  have hab (i : Fin k) : x (a g i) < x (b g i) := hlt g (by simp only [grid_val]; omega)
  have hP {i : Fin k} {p : Point} (hp : p ∈ P i) := (mem_filter.mp hp).2
  refine ⟨u g, ⟨⟨P, fun _ => filter_subset _ _, hlarge, ?_, ?_⟩⟩⟩
  · intro i j hij p q hp hq
    exact ((hP hp).2.1 j hij).trans ((hab j).trans (hP hq).1)
  · intro i j l hij hjl p q r hp hq hr
    exact pocket_turn hab hij hjl (hP hp) (hP hq) (hP hr)

private def Chord (x y : Point → ℝ) (a b p q : Point) : Prop :=
  0 < area x y a p q ∧ area x y p q b < 0

private lemma chord_iff {x y : Point → ℝ} {a b p q : Point}
    (hp : x a < x p ∧ x p < x b) (hq : x a < x q ∧ x q < x b) :
    Chord x y a b p q ↔
      area x y a b p / (x p - x a) < area x y a b q / (x q - x a) ∧
      area x y a b p / (x b - x p) < area x y a b q / (x b - x q) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr hp.1) (sub_pos.mpr hq.1),
    div_lt_div_iff₀ (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)]
  have e₁ : (x b - x a) * area x y a p q =
      area x y a b q * (x p - x a) - area x y a b p * (x q - x a) := by unfold area; ring
  have e₂ : (x b - x a) * area x y p q b =
      area x y a b p * (x b - x q) - area x y a b q * (x b - x p) := by unfold area; ring
  have hab := sub_pos.mpr (hp.1.trans hp.2)
  unfold Chord
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · linarith only [e₁, mul_pos hab h₁]
    · linarith only [e₂, mul_neg_of_pos_of_neg hab h₂]
  · rintro ⟨h₁, h₂⟩
    constructor
    · apply (mul_pos_iff_of_pos_left hab).mp
      linarith only [e₁, h₁]
    · by_contra! h
      linarith only [e₂, h₂, mul_nonneg hab.le h]

private lemma chord_trans {x y : Point → ℝ} {a b p q r : Point}
    (hp : x a < x p ∧ x p < x b) (hq : x a < x q ∧ x q < x b)
    (hr : x a < x r ∧ x r < x b) (h₁ : Chord x y a b p q) (h₂ : Chord x y a b q r) :
    Chord x y a b p r := by
  rw [chord_iff hp hq] at h₁
  rw [chord_iff hq hr] at h₂
  exact (chord_iff hp hr).mpr ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

private lemma chord_increases {x y : Form} {a b p q : Point} (h : Chord x y a b p q) :
    line x y a b p < line x y a b q := by
  have eq : line x y a b q - line x y a b p = area x y a p q - area x y p q b := by
    simp only [line, area, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  linarith only [eq, h.1, h.2]

private lemma chord_anticap {x y : Point → ℝ} {a p q b : Point}
    (ha : x a < x p) (hp : x p < x q) (hb : x q < x b) (hcap : area x y a q b < 0)
    (h₁ : area x y a p q ≠ 0) (h₂ : area x y p q b ≠ 0)
    (h₃ : ¬ Chord x y a b p q) (h₄ : ¬ Chord x y a b q p) :
    area x y a p q < 0 ∧ area x y p q b < 0 := by
  rcases lt_or_gt_of_ne h₁ with h | h <;> rcases lt_or_gt_of_ne h₂ with h' | h'
  · exact ⟨h, h'⟩
  · apply (h₄ ⟨?_, ?_⟩).elim
    · rw [area_swap_tail]
      linarith
    · rw [area_swap]; linarith
  · exact (h₃ ⟨h, h'⟩).elim
  · have hn : area x (-y) a p q < 0 := by rw [area_flip]; linarith
    have hn' : area x (-y) p q b < 0 := by rw [area_flip]; linarith
    have e := (quad ha hp hb hn hn').2
    rw [area_flip] at e
    linarith

private lemma max_subset {α : Type*} (S : Finset α) (P : Finset α → Prop) (h₀ : P ∅) :
    ∃ A ⊆ S, P A ∧ ∀ B ⊆ S, P B → B.card ≤ A.card := by
  let F := S.powerset.filter P
  obtain ⟨A, hA, hmax⟩ := F.exists_max_image card ⟨∅, by simp [F, h₀]⟩
  obtain ⟨hAS, hP⟩ := mem_filter.mp hA
  exact ⟨A, mem_powerset.mp hAS, hP, fun B hB h => hmax B (mem_filter.mpr ⟨mem_powerset.mpr hB, h⟩)⟩

/-- The length of a longest chain below a point strictly increases along
the order, so each fiber of the length function is an antichain. -/
private lemma mirsky {α : Type*} {r : α → α → Prop} (key : α → ℝ)
    (hkey : ∀ ⦃a b⦄, r a b → key a < key b) (S : Finset α) (W : ℕ)
    (ht : ∀ ⦃a b c⦄, a ∈ S → b ∈ S → c ∈ S → r a b → r b c → r a c)
    (hw : ∀ A ⊆ S, (∀ a ∈ A, ∀ b ∈ A, ¬ r a b) → A.card ≤ W) :
    ∃ A ⊆ S, IsChain r (A : Set α) ∧ S.card ≤ W * A.card := by
  obtain ⟨A, hA, hAch, hmax⟩ := max_subset S (fun C => IsChain r (C : Set α)) (by simp)
  choose T hT hbelow hb using fun p =>
    max_subset S (fun C => IsChain r (C : Set α) ∧ ∀ q ∈ C, r q p) (by simp)
  have hnot p : p ∉ T p := fun h => (hkey ((hbelow p).2 p h)).false
  have hsub p (hp : p ∈ S) : insert p (T p) ⊆ S := insert_subset_iff.mpr ⟨hp, hT p⟩
  have hch p : IsChain r (↑(insert p (T p)) : Set α) := by
    rw [coe_insert]
    exact (hbelow p).1.insert fun q hq _ => Or.inr ((hbelow p).2 q hq)
  have hmap p (hp : p ∈ S) : (T p).card ∈ range A.card := by
    have h := hmax _ (hsub p hp) (hch p)
    rw [card_insert_of_notMem (hnot p)] at h
    exact mem_range.mpr (by omega)
  have rise p q (hp : p ∈ S) (hq : q ∈ S) (h : r p q) : (T p).card < (T q).card := by
    have hh := hb q _ (hsub p hp) ⟨hch p, ?_⟩
    · rw [card_insert_of_notMem (hnot p)] at hh
      omega
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact h
      · exact ht (hT p hz) hp hq ((hbelow p).2 z hz) h
  refine ⟨A, hA, hAch, ?_⟩
  simpa using card_le_mul_card_image_of_maps_to hmap W (fun i _ =>
    hw _ (filter_subset _ _) fun p hp q hq h => by
      obtain ⟨hp, e⟩ := mem_filter.mp hp
      obtain ⟨hq, e'⟩ := mem_filter.mp hq
      exact (rise p q hp hq h).ne (e.trans e'.symm))

private lemma chord_order {x y : Form} {a b : Point} {Q : Finset Point}
    (h : IsChain (Chord x y a b) (Q : Set Point)) :
    Set.InjOn (line x y a b) (Q : Set Point) ∧
      ∀ ⦃p q⦄, p ∈ Q → q ∈ Q → line x y a b p < line x y a b q → Chord x y a b p q := by
  constructor
  · intro p hp q hq e
    by_contra hne
    rcases h hp hq hne with h | h
    · exact (chord_increases h).ne e
    · exact (chord_increases h).ne e.symm
  · intro p q hp hq hpq
    exact (h hp hq (ne_of_apply_ne _ hpq.ne)).resolve_right fun h => (chord_increases h).not_gt hpq

private lemma area_rekey (x y : Form) (a b p q r : Point) :
    area (line x y a b) x p q r = -((x b - x a) * area x y p q r) := by
  simp only [line, area, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma chain_general {x y : Form} {X Q : Finset Point} {a b : Point}
    (hg : General x y X) (hQ : Q ⊆ X) (hab : x a < x b)
    (hch : IsChain (Chord x y a b) (Q : Set Point)) :
    General (line x y a b) x Q := by
  refine ⟨(chord_order hch).1, ?_⟩
  intro p q r hp hq hr hpq hqr hpr
  rw [area_rekey]
  exact neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hab.ne')
    (hg.2 (hQ hp) (hQ hq) (hQ hr) hpq hqr hpr))

private lemma chord_mix (x y : Point → ℝ) (a b p q r : Point) :
    area x y a b q * area x y p q r =
      area x y a p q * area x y q r b - area x y a q r * area x y p q b := by
  unfold area
  ring

private lemma left_mix {x y : Point → ℝ} {a b p q r : Point}
    (h : Chord x y a b p q) (hq : 0 < area x y a b q)
    (h₁ : area x y a q r < 0) (h₂ : area x y q r b < 0) :
    area x y p q r < 0 := by
  apply (mul_lt_mul_iff_right₀ hq).mp
  rw [mul_zero]
  linarith only [chord_mix x y a b p q r, mul_neg_of_pos_of_neg h.1 h₂, mul_pos_of_neg_of_neg h₁ h.2]

private lemma right_mix {x y : Point → ℝ} {a b p q r : Point}
    (h : Chord x y a b p q) (hq : 0 < area x y a b q)
    (h₁ : area x y a r q < 0) (h₂ : area x y r q b < 0) :
    area x y r q p < 0 := by
  have h₁' : 0 < area x y a q r := by rw [area_swap_tail]; linarith
  have h₂' : 0 < area x y q r b := by rw [area_swap]; linarith
  rw [area_rev, neg_lt_zero]
  apply (mul_pos_iff_of_pos_left hq).mp
  linarith only [chord_mix x y a b p q r, mul_pos h.1 h₂', mul_neg_of_pos_of_neg h₁' h.2]

private lemma neighbors {x y : Form} {X A B : Finset Point} {a b : Point} {n : ℕ}
    (hn : 3 ≤ n) (hAX : A ⊆ X) (hBX : B ⊆ X) (hab : x a < x b)
    (hA : IsChain (Chord x y a b) (A : Set Point))
    (hB : IsChain (Chord x y a b) (B : Set Point))
    (hsep : ∀ ⦃p q⦄, p ∈ A → q ∈ B → x p < x q)
    (hupA : ∀ p ∈ A, 0 < area x y a b p) (hupB : ∀ q ∈ B, 0 < area x y a b q)
    (hmix : ∀ ⦃p q⦄, p ∈ A → q ∈ B → area x y a p q < 0 ∧ area x y p q b < 0)
    (hleft : Cap (line x y a b) (-x : Form) A) (hright : Cap (line x y a b) x B)
    (hc : n ≤ A.card + B.card) : HasConvexNGon n (X : Set Point) := by
  obtain ⟨l, hl, hlc, hls⟩ := sorted_list (chord_order hA).1
  obtain ⟨r, hr, hrc, hrs⟩ := sorted_list (chord_order hB).1
  have hlm p (hp : p ∈ l) : p ∈ A := hl ▸ List.mem_toFinset.mpr hp
  have hrm p (hp : p ∈ r) : p ∈ B := hr ▸ List.mem_toFinset.mpr hp
  have hscale := sub_pos.mpr hab
  have hltri : l.Triplewise fun p q r => area x y p q r < 0 := by
    apply triple_of_sorted hls
    intro p q r hp hq hr hpq hqr
    have h := hleft (hlm p hp) (hlm q hq) (hlm r hr) hpq hqr
    change area (line x y a b) (-(x : Point → ℝ)) p q r < 0 at h
    rw [area_flip, area_rekey, neg_neg] at h
    exact (mul_lt_mul_iff_right₀ hscale).mp (by simpa only [mul_zero] using h)
  have hrtri : r.reverse.Triplewise fun p q r => area x y p q r < 0 := by
    apply List.triplewise_reverse.mpr
    apply triple_of_sorted hrs
    intro p q r hp hq hr hpq hqr
    have h := hright (hrm p hp) (hrm q hq) (hrm r hr) hpq hqr
    rw [area_rekey, neg_lt_zero] at h
    rw [area_rev, neg_lt_zero]
    exact (mul_pos_iff_of_pos_left hscale).mp h
  have hlch : l.Pairwise (Chord x y a b) := hls.imp_of_mem fun hp hq h =>
    (chord_order hA).2 (hlm _ hp) (hlm _ hq) h
  have hrch : r.reverse.Pairwise (fun p q => Chord x y a b q p) :=
    List.pairwise_reverse.mpr (hrs.imp_of_mem fun hp hq h =>
      (chord_order hB).2 (hrm _ hp) (hrm _ hq) h)
  have htri : (l ++ r.reverse).Triplewise (fun p q r => area x y p q r < 0) := by
    refine List.triplewise_append.mpr ⟨hltri, hrtri, ?_, ?_⟩
    · intro p hp
      apply hrch.imp_of_mem
      intro q r hq _ hqr
      have hqB := hrm q (List.mem_reverse.mp hq)
      exact right_mix hqr (hupB q hqB) (hmix (hlm p hp) hqB).1 (hmix (hlm p hp) hqB).2
    · intro r hr
      apply hlch.imp_of_mem
      intro p q _ hq hpq
      have hrB := hrm r (List.mem_reverse.mp hr)
      exact left_mix hpq (hupA q (hlm q hq)) (hmix (hlm q hq) hrB).1 (hmix (hlm q hq) hrB).2
  have hU : (l ++ r.reverse).toFinset = A ∪ B := by
    ext p
    simp only [List.mem_toFinset, List.mem_append, List.mem_reverse, mem_union, ← hl, ← hr]
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ hp hq => (hsep hp hq).false
  refine gon_of_subset (union_subset hAX hBX) (by rwa [card_union_of_disjoint hd]) ?_
  rw [← hU]
  exact polygon x y (by simpa [hlc, hrc] using hn.trans hc) htri

private lemma diagonal {B n : ℕ} (hB : 0 < B) (a b : Fin (B + 1) → ℕ)
    (h0 : b 0 < n) (hnext : ∀ i : Fin B, a i.castSucc + b i.succ < n) :
    ∃ i, a i + b i ≤ n + n / B := by
  by_contra! h
  have step (i : Fin B) : n / B + 1 + b i.succ ≤ b i.castSucc := by
    have h₁ := h i.castSucc
    have h₂ := hnext i
    omega
  have loop (i : ℕ) (hi : i ≤ B) : i * (n / B + 1) + b ⟨i, by omega⟩ ≤ b 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ := ih (by omega)
      have h₂ := step ⟨i, by omega⟩
      change n / B + 1 + b ⟨i + 1, by omega⟩ ≤ b ⟨i, by omega⟩ at h₂
      rw [Nat.succ_mul]
      omega
  have hlast := loop B le_rfl
  have hbig := Nat.lt_mul_div_succ n hB
  omega

private lemma grid_col {M K : ℕ} (r : Fin M) {i j : Fin K} (hij : i < j) :
    grid r i < grid r j := Nat.add_lt_add_right hij _

private lemma grid_row {M K : ℕ} {r s : Fin M} (hrs : r < s) (i j : Fin K) :
    grid r i < grid s j := by
  change i.val + K * r.val < j.val + K * s.val
  have h₁ : i.val + K * r.val < K * (r.val + 1) := by rw [Nat.mul_succ]; omega
  exact h₁.trans_le ((Nat.mul_le_mul_left K hrs).trans (Nat.le_add_left _ _))

/-- In some block every antichain is small, since supporting caps in all
blocks could be joined. In that block the two longest arcs on neighboring
chains constrain the size of at least one chain. -/
private theorem block_bound {x y : Form} {X : Finset Point} {M B m n L : ℕ}
    (hB : 0 < B) (hn : 3 ≤ n) (hcut : n ≤ M * (m + 2))
    (hg : General x y X) (no : ¬ HasConvexNGon n (X : Set Point))
    (P : Parts x y X (M * (B + 3)) L) :
    L < (n - 2 + m).choose m * 2 ^ (n + n / B) := by
  let E (r : Fin M) (j : Fin (B + 3)) := P.part (grid r j)
  let z := Fin.last (B + 2)
  let mid (j : Fin (B + 1)) : Fin (B + 3) := ⟨j.val + 1, by omega⟩
  have hmid₁ (j : Fin (B + 1)) : 0 < mid j := by change 0 < j.val + 1; omega
  have hmid₂ (j : Fin (B + 1)) : mid j < z := by change j.val + 1 < B + 2; omega
  have hE (r) (j) : (E r j).Nonempty :=
    card_pos.mp ((Nat.zero_le L).trans_lt (P.large _))
  choose a ha using fun r => hE r 0
  choose b hb using fun r => hE r z
  have strip r j {p : Point} (hp : p ∈ E r (mid j)) : x (a r) < x p ∧ x p < x (b r) :=
    ⟨P.sep (grid_col r (hmid₁ j)) (ha r) hp, P.sep (grid_col r (hmid₂ j)) hp (hb r)⟩
  have upper r j {p : Point} (hp : p ∈ E r (mid j)) : area x y (a r) p (b r) < 0 :=
    P.turn (grid_col r (hmid₁ j)) (grid_col r (hmid₂ j)) (ha r) hp (hb r)
  have supp r j {p q : Point} (hp : p ∈ E r (mid j)) (hq : q ∈ E r (mid j)) (h : x p < x q)
      (h₁ : ¬ Chord x y (a r) (b r) p q) (h₂ : ¬ Chord x y (a r) (b r) q p) :
      area x y (a r) p q < 0 ∧ area x y p q (b r) < 0 := by
    have hpa := (strip r j hp).1
    have hqb := (strip r j hq).2
    have hne {p q : Point} (h : x p < x q) := ne_of_apply_ne x h.ne
    exact chord_anticap hpa h hqb (upper r j hq)
      (hg.2 (P.sub _ (ha r)) (P.sub _ hp) (P.sub _ hq) (hne hpa) (hne h) (hne (hpa.trans h)))
      (hg.2 (P.sub _ hp) (P.sub _ hq) (P.sub _ (hb r)) (hne h) (hne hqb) (hne (h.trans hqb))) h₁ h₂
  have good : ∃ r, ∀ j A, A ⊆ E r (mid j) →
      (∀ p ∈ A, ∀ q ∈ A, ¬ Chord x y (a r) (b r) p q) → ¬ HasCap x y A (m + 2) := by
    by_contra! bad
    choose j A hA ht hex using bad
    choose T hT hTc hcap using hex
    let U := univ.biUnion T
    have memE r {p : Point} (hp : p ∈ T r) : p ∈ E r (mid (j r)) := hA r (hT r hp)
    have hU : U ⊆ X := by
      intro p hp
      obtain ⟨r, -, hr⟩ := mem_biUnion.mp hp
      exact P.sub _ (memE r hr)
    have before {i j' : Fin M} (h : i < j') {p q : Point} (hp : p ∈ T i) (hq : q ∈ T j') :
        x p < x q := P.sep (grid_row h _ _) (memE i hp) (memE j' hq)
    have ord {i j' : Fin M} {p q : Point} (hp : p ∈ T i) (hq : q ∈ T j') (h : x p ≤ x q) :
        i ≤ j' := le_of_not_gt fun hlt => (before hlt hq hp).not_ge h
    have hdis : (↑(univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint T := by
      intro r _ s _ hrs
      exact Finset.disjoint_left.mpr fun _ hp hq => hrs (le_antisymm (ord hp hq le_rfl) (ord hq hp le_rfl))
    have hUc : n ≤ U.card := by
      dsimp [U]
      rw [card_biUnion hdis]
      simpa [hTc] using hcut
    apply no
    apply cap_gon (hg.1.mono hU) hn hU hUc
    intro p q t hp hq ht' hpq hqt
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hp
    obtain ⟨j', -, hj⟩ := mem_biUnion.mp hq
    obtain ⟨l, -, hl⟩ := mem_biUnion.mp ht'
    have cross r {p q : Point} (hp : p ∈ T r) (hq : q ∈ T r) (h : x p < x q) :=
      supp r (j r) (memE r hp) (memE r hq) h (ht r p (hT r hp) q (hT r hq)) (ht r q (hT r hq) p (hT r hp))
    rcases lt_or_eq_of_le (ord hi hj hpq.le) with hij | rfl <;>
      rcases lt_or_eq_of_le (ord hj hl hqt.le) with hjl | rfl
    · exact P.turn (grid_row hij _ _) (grid_row hjl _ _) (memE i hi) (memE j' hj) (memE l hl)
    · exact (quad (P.sep (grid_row hij _ _) (memE i hi) (ha j'))
        (strip j' (j j') (memE j' hj)).1 hqt
        (P.turn (grid_row hij _ _) (grid_col j' (hmid₁ _)) (memE i hi) (ha j') (memE j' hj))
        (cross j' hj hl hqt).1).2
    · exact (quad hpq (strip i (j i) (memE i hj)).2
        (P.sep (grid_row hjl _ _) (hb i) (memE l hl))
        (cross i hi hj hpq).2
        (P.turn (grid_col i (hmid₂ _)) (grid_row hjl _ _) (memE i hj) (hb i) (memE l hl))).1
    · exact hcap i hi hj hl hpq hqt
  obtain ⟨r, hr⟩ := good
  let W := (n - 2 + m).choose m
  let R := Chord x y (a r) (b r)
  let key := line x y (a r) (b r)
  have hab : x (a r) < x (b r) :=
    P.sep (grid_col r (show (0 : Fin (B + 3)) < z by change 0 < B + 2; omega)) (ha r) (hb r)
  have hchains j : ∃ Q ⊆ E r (mid j), IsChain R (Q : Set Point) ∧ (E r (mid j)).card ≤ W * Q.card := by
    apply mirsky key (fun {_ _} h => chord_increases h)
    · intro p q t hp hq ht
      exact chord_trans (strip r j hp) (strip r j hq) (strip r j ht)
    · intro A hA hanti
      have hAX : A ⊆ X := hA.trans (P.sub _)
      apply cup_cap (hg.mono hAX) (n - 2) m _ (hr j A hA hanti)
      rintro ⟨C, hC, hCc, hCcap⟩
      have hCX := hC.trans hAX
      exact no (cap_gon (y := -y) (hg.1.mono hCX) hn hCX (by omega) hCcap)
  choose Q hQ hQch hQsz using hchains
  choose A hA hAc hAmax using fun i => max_subset (Q i) (Cap key (-x : Form)) (by simp [Cap])
  choose C hC hCc hCmax using fun i => max_subset (Q i) (Cap key x) (by simp [Cap])
  have hsub j : Q j ⊆ X := (hQ j).trans (P.sub _)
  have right_small : (C 0).card < n := by
    by_contra! h
    exact no (cap_gon ((chord_order (hQch 0)).1.mono (hC 0)) hn ((hC 0).trans (hsub 0)) h (hCc 0))
  have nearby (i : Fin B) : (A i.castSucc).card + (C i.succ).card < n := by
    by_contra! h
    have hm : grid r (mid i.castSucc) < grid r (mid i.succ) := grid_col r (by
      change i.val + 1 < i.val + 1 + 1
      omega)
    have hA' := (hA i.castSucc).trans (hQ i.castSucc)
    have hC' := (hC i.succ).trans (hQ i.succ)
    exact no (neighbors hn ((hA i.castSucc).trans (hsub _)) ((hC i.succ).trans (hsub _)) hab
      (IsChain.mono (hA i.castSucc) (hQch _)) (IsChain.mono (hC i.succ) (hQch _))
      (fun {_ _} hp hq => P.sep hm (hA' hp) (hC' hq))
      (fun p hp => by rw [area_swap_tail]; linarith [upper r _ (hA' hp)])
      (fun q hq => by rw [area_swap_tail]; linarith [upper r _ (hC' hq)])
      (fun {_ _} hp hq => ⟨P.turn (grid_col r (hmid₁ _)) hm (ha r) (hA' hp) (hC' hq),
        P.turn hm (grid_col r (hmid₂ _)) (hA' hp) (hC' hq) (hb r)⟩)
      (hAc _) (hCc _) h)
  obtain ⟨j, hj⟩ := diagonal hB (fun i => (A i).card) (fun i => (C i).card) right_small nearby
  have hd := cup_cap (chain_general hg (hsub j) hab (hQch j)) (A j).card (C j).card
    (fun ⟨T, hT, he, hc⟩ => by have := hAmax j T hT hc; omega)
    (fun ⟨T, hT, he, hc⟩ => by have := hCmax j T hT hc; omega)
  have hp := hd.trans ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hj))
  exact (P.large (grid r (mid j))).trans_le ((hQsz j).trans (Nat.mul_le_mul_left W hp))

private lemma general_forms (X : Finset Point) (hX : NonTrilinear (X : Set Point)) :
    ∃ x y : Form, General x y X := by
  let u : Form := EuclideanSpace.projₗ 0
  let y : Form := EuclideanSpace.projₗ 1
  let bad := (X ×ˢ X).image fun pq => (u pq.2 - u pq.1) / (y pq.1 - y pq.2)
  obtain ⟨t, ht⟩ := bad.exists_notMem
  let x := u + t • y
  have hx p : x p = u p + t * y p := rfl
  have ext p q (h₁ : x p = x q) (h₂ : y p = y q) : p = q := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change u p = u q
      rw [hx, hx, h₂] at h₁
      exact add_right_cancel h₁
    · exact h₂
  have hi : Set.InjOn x (X : Set Point) := by
    intro p hp q hq he
    by_cases h : y p = y q
    · exact ext p q he h
    · exfalso
      apply ht
      refine mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hp, hq⟩, ?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
      simp only [hx] at he
      linarith
  refine ⟨x, y, hi, ?_⟩
  intro a b c ha hb hc hab hbc hac hz
  have hne : x b - x a ≠ 0 := sub_ne_zero.mpr fun e => hab (hi hb ha e).symm
  let r := (x c - x a) / (x b - x a)
  have hd : c - a = r • (b - a) := by
    apply ext
    · simp only [map_sub, map_smul, smul_eq_mul, r, div_mul_cancel₀ _ hne]
    · simp only [map_sub, map_smul, smul_eq_mul, r, div_mul_eq_mul_div]
      apply (eq_div_iff hne).mpr
      unfold area at hz
      linarith only [hz]
  apply hX ha hb hc hab hbc hac
  refine (collinear_iff_of_mem (show a ∈ ({a, b, c} : Set Point) by simp)).mpr ⟨b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨r, by rw [← hd]; change p = p - a + a; exact (sub_add_cancel p a).symm⟩

private def threshold (M B n : ℕ) : ℕ :=
  (n - 2 + n / M).choose (n / M) * 2 ^ (n + n / B)

private lemma card_threshold {M B : ℕ} (hM : 0 < M) (hB : 0 < B) :
    ∃ D : ℕ, 0 < D ∧ ∀ n ≥ 3, D * (threshold M B n + 1) ∈ Erdos107.cardSet n := by
  obtain ⟨D, hD, hit⟩ := large_parts (M * (B + 3)) (by positivity)
  refine ⟨D, hD, fun n hn X hX hnt => ?_⟩
  obtain ⟨x, y, hg⟩ := general_forms X hnt
  obtain ⟨u, ⟨P⟩⟩ := hit hg hX.ge
  have hcut : n ≤ M * (n / M + 2) :=
    (Nat.lt_mul_div_succ n hM).le.trans (Nat.mul_le_mul_left _ (by omega))
  by_contra hno
  cases u
  · exact (lt_irrefl _) (block_bound (y := -y) hB hn hcut hg.flip hno P)
  · exact (lt_irrefl _) (block_bound hB hn hcut hg hno P)

private noncomputable def pow2 (r : ℝ) : ℝ := (2 : ℝ) ^ r

private lemma pow2_mono : Monotone pow2 :=
  fun _ _ h => Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private lemma pow2_pos (r : ℝ) : 0 < pow2 r := Real.rpow_pos_of_pos (by norm_num) _

private lemma pow2_add (a b : ℝ) : pow2 (a + b) = pow2 a * pow2 b := Real.rpow_add (by norm_num) _ _

private lemma pow2_nat (n : ℕ) : pow2 n = (2 : ℝ) ^ n := Real.rpow_natCast _ _

private lemma pow2_scale (a : ℝ) (n : ℕ) : (pow2 a) ^ n = pow2 (a * n) := by
  rw [pow2, pow2, Real.rpow_mul (by norm_num), Real.rpow_natCast]

private lemma grows (δ c : ℝ) (hδ : 0 < δ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, c ≤ pow2 (δ * n) := by
  filter_upwards [tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) (Real.logb 2 c / δ)] with n hn
  exact (Real.logb_le_iff_le_rpow (by norm_num) hc).mp (by linarith [(div_le_iff₀ hδ).mp hn])

private lemma weighted_choose (a b : ℕ) {K : ℝ} (hK : 0 < K) :
    ((a + b).choose b : ℝ) ≤ K ^ b * (1 + 1 / K) ^ (a + b) := by
  have hmem : b ∈ range (a + b + 1) := mem_range.mpr (by omega)
  have h := single_le_sum
    (f := fun j => (1 / K) ^ j * (1 : ℝ) ^ (a + b - j) * ((a + b).choose j : ℝ))
    (fun j _ => by positivity) hmem
  rw [← add_pow] at h
  have h' : ((a + b).choose b : ℝ) * (1 / K) ^ b ≤ (1 + 1 / K) ^ (a + b) := by
    simpa [add_comm, mul_comm] using h
  calc
    _ = K ^ b * (((a + b).choose b : ℝ) * (1 / K) ^ b) := by
      rw [mul_left_comm, ← mul_pow, mul_one_div_cancel hK.ne', one_pow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)

private lemma small_threshold {δ K : ℝ} {M B n : ℕ} (hδ : 0 < δ) (hK : 0 < K)
    (hK' : 1 + 1 / K = pow2 (δ / 2)) (hM : K ≤ pow2 (δ * M)) (hB : 1 ≤ δ * B) :
    (threshold M B n : ℝ) ≤ pow2 ((1 + 3 * δ) * n) := by
  let m := n / M
  have hm : m ≤ n := Nat.div_le_self _ _
  have hMn : (M : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n M
  have hBdiv : ((n / B : ℕ) : ℝ) ≤ δ * n := by
    have h₁ : (B : ℝ) * ((n / B : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n B
    have h₂ := mul_le_mul_of_nonneg_right hB (show (0 : ℝ) ≤ (n / B : ℕ) by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h₁ hδ.le]
  have h₁ := pow_le_pow_left₀ hK.le hM m
  rw [pow2_scale] at h₁
  have h₂ : (δ / 2) * ((n - 2 + m : ℕ) : ℝ) ≤ δ * n := by
    have h : ((n - 2 + m : ℕ) : ℝ) ≤ (2 : ℝ) * n := by exact_mod_cast (show n - 2 + m ≤ 2 * n by omega)
    nlinarith [mul_le_mul_of_nonneg_left h hδ.le]
  have h₃ : ((n + n / B : ℕ) : ℝ) ≤ (1 + δ) * n := by push_cast; linarith
  have hW := weighted_choose (n - 2) m hK
  rw [hK', pow2_scale] at hW
  dsimp [threshold]
  push_cast
  rw [← pow2_nat]
  calc
    _ ≤ (pow2 (δ * n) * pow2 (δ * n)) * pow2 ((1 + δ) * n) := by
      apply mul_le_mul _ (pow2_mono h₃) (pow2_pos _).le (mul_nonneg (pow2_pos _).le (pow2_pos _).le)
      exact hW.trans (mul_le_mul (h₁.trans (pow2_mono (by nlinarith [mul_le_mul_of_nonneg_left hMn hδ.le])))
        (pow2_mono h₂) (pow2_pos _).le (pow2_pos _).le)
    _ = _ := by rw [← pow2_add, ← pow2_add]; congr 1; ring

private lemma eventual_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Erdos107.f n : ℝ) ≤ pow2 ((1 + ε) * n) := by
  let δ := ε / 4
  have hδ : 0 < δ := by positivity
  have h₀ : 1 < pow2 (δ / 2) := Real.one_lt_rpow (by norm_num) (by positivity)
  let K := (pow2 (δ / 2) - 1)⁻¹
  have hK : 0 < K := inv_pos.mpr (sub_pos.mpr h₀)
  have hK' : 1 + 1 / K = pow2 (δ / 2) := by simp [K]
  obtain ⟨M, hM, hKM⟩ := ((eventually_gt_atTop 0).and (grows δ K hδ hK)).exists
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / δ)
  have hBp : 0 < B := Nat.cast_pos.mp ((by positivity : (0 : ℝ) < 1 / δ).trans hB)
  have hB' : 1 ≤ δ * (B : ℝ) := by linarith [(div_lt_iff₀ hδ).mp hB]
  obtain ⟨D, hD, hd⟩ := card_threshold hM hBp
  filter_upwards [eventually_ge_atTop 3, grows δ (2 * (D : ℝ)) hδ (by positivity)] with n hn hg
  have hf : (Erdos107.f n : ℝ) ≤ ((D * (threshold M B n + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sInf_le (hd n hn))
  have hb := small_threshold (n := n) hδ hK hK' hKM hB'
  have hpow : (1 : ℝ) ≤ pow2 ((1 + 3 * δ) * n) := Real.one_le_rpow (by norm_num) (by positivity)
  refine hf.trans ?_
  push_cast
  calc
    _ ≤ (2 * (D : ℝ)) * pow2 ((1 + 3 * δ) * n) := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hb hpow) (Nat.cast_nonneg D)
      linarith
    _ ≤ pow2 (δ * n) * pow2 ((1 + 3 * δ) * n) := mul_le_mul_of_nonneg_right hg (pow2_pos _).le
    _ = _ := by rw [← pow2_add]; congr 1; dsimp [δ]; ring

end OMA.SuBound

open OMA.SuBound in
theorem OMA.solution : type_of% @Erdos107.variants.su_bound := by
  let f (n : ℕ) : ℝ := max (Erdos107.f n : ℝ) 1
  let r (n : ℕ) : ℝ := max (Real.logb 2 (f n) - n) 0
  have hf (n) : 0 < f n := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨r, isLittleO_iff.mpr fun ε hε => ?_, fun n _ => ?_⟩
  · filter_upwards [eventual_bound ε hε] with n hn
    have h : f n ≤ pow2 ((1 + ε) * n) :=
      max_le hn (Real.one_le_rpow (by norm_num) (by positivity))
    have hlog := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (hf n)).mpr h
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact max_le (by linarith) (by positivity)
  · apply (le_max_left _ _).trans
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (hf n)).mp
    linarith [le_max_left (Real.logb 2 (f n) - n) (0 : ℝ)]
