import OMAStatements.S_mo_498132

/-!
Source: https://mathoverflow.net/questions/498132 (cacha)
Credit: @Cameron-Lyons (Codex)

Expand the reflected form over subfaces and collect Euler defects by
cardinality. For chains of flats we derive a recurrence by last flat.
At the endpoint it gives the Möbius function. A proof of Weisner's
identity by grouping flats then gives positivity and the Boolean
obstruction. On the Boolean lattice the inverse binomial transform
interchanges the h-variables. We also prove the sharp lower bound by
covering the points outside a hyperplane with controlled complements.
-/

namespace OMA.S_mo_498132
noncomputable section
open Finset
open scoped Classical

variable {α : Type*}

/-- The h-form of the flags of nonempty proper flats, by last flat Y.
The empty flat stands for the empty chain. Its h-form is set to 1. -/
def flagsH (M : Geometry α) (X : Finset α) (s t : ℤ) : ℤ :=
  X.strongInductionOn (p := fun _ => ℤ) fun B recur =>
    if B = ∅ then 1 else
      ∑ Y ∈ ((lower M B).erase B).attach,
        (s - t) ^ (M.rk B - M.rk Y.val - 1) * (if Y.val = ∅ then 1 else t) *
          recur Y.val (Finset.ssubset_iff_subset_ne.mpr
            ⟨mem_powerset.mp (mem_filter.mp (mem_erase.mp Y.property).2).1,
               (mem_erase.mp Y.property).1⟩)

theorem orbitFormula {K : Finset (Finset α)} {d : ℕ} (hK : Faces K d)
    {n : ℕ} (h : d ≤ n) (q : ℤ) :
    orbitE K n q = (q - 1) ^ (n - d) * fanH K d q 1 := by
  unfold orbitE fanH
  rw [mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have h' := hK.2.1 S hS
  rw [one_pow, one_mul, ← pow_add, show n - d + (d - S.card) = n - S.card by omega]

theorem reflectH {K : Finset (Finset α)} {d : ℕ} (hK : Faces K d) (s t : ℤ) :
    fanH K d t s =
      ∑ T ∈ K, localIndex K d T * (t ^ T.card * (s - t) ^ (d - T.card)) := by
  unfold localIndex
  simp only [sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S hS => ?_
  have hS' := hK.2.1 S hS
  rw [← sum_filter, show K.filter (fun T => T ⊆ S) = S.powerset by
    ext T
    simp only [mem_filter, mem_powerset]
    exact and_iff_right_of_imp (hK.2.2 S hS T)]
  rw [show s ^ S.card = (t + (s - t)) ^ S.card by rw [add_sub_cancel],
    ← sum_pow_mul_eq_add_pow, sum_mul]
  refine sum_congr rfl fun T hT => ?_
  have hl := card_le_card (mem_powerset.mp hT)
  rw [show d - T.card = S.card - T.card + (d - S.card) by omega,
      pow_add, show t - s = (-1 : ℤ) * (s - t) by ring, mul_pow]
  ring

open Polynomial in
theorem checkLinks {K : Finset (Finset α)} {d : ℕ} (hK : Faces K d) :
    (∀ s t : ℤ, fanH K d s t = fanH K d t s) ↔ linkTest K d := by
  let e := fun T => localIndex K d T - 1
  have hdef (s t : ℤ) : fanH K d t s - fanH K d s t =
      ∑ T ∈ K, e T * (t ^ T.card * (s - t) ^ (d - T.card)) := by
    rw [reflectH hK, fanH, ← sum_sub_distrib]
    exact sum_congr rfl fun T _ => by dsimp [e]; ring
  constructor
  · intro H i
    have hp : (∑ T ∈ K, C (e T) * (X : ℤ[X]) ^ T.card) = 0 := by
      apply Polynomial.funext
      intro t
      have he := hdef (t + 1) t
      rw [H t, sub_self] at he
      simpa [Polynomial.eval_finsetSum] using he.symm
    have hi := congrArg (fun p : ℤ[X] => p.coeff i) hp
    simp only [Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hi
    simpa only [sum_filter, eq_comm, e] using hi
  · intro H s t
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [hdef, ← sum_fiberwise_of_maps_to (t := range (d + 1)) (g := fun T => T.card)
      (fun T hT => mem_range.mpr (Nat.lt_succ_of_le (hK.2.1 T hT)))]
    refine sum_eq_zero fun i _ => ?_
    calc
      _ = ∑ T ∈ K with T.card = i, e T * (t ^ i * (s - t) ^ (d - i)) := by
        exact sum_congr rfl fun T hT => by rw [(mem_filter.mp hT).2]
      _ = 0 := by rw [← sum_mul, show (∑ T ∈ K with T.card = i, e T) = 0 from H i, zero_mul]

variable (M : Geometry α) {X Y : Finset α}

theorem lo_mem : Y ∈ lower M X ↔ Y ⊆ X ∧ M.cl Y = Y := by
  simp [lower]

theorem proper_mem :
    Y ∈ (lower M X).erase X ↔ Y ⊂ X ∧ M.cl Y = Y := by
  rw [mem_erase, lo_mem, Finset.ssubset_iff_subset_ne]
  tauto

theorem flags_base (s t : ℤ) : flagsH M ∅ s t = 1 := by
  unfold flagsH
  rw [strongInductionOn_eq]
  simp

theorem flags_rec (hne : X ≠ ∅) (s t : ℤ) :
    flagsH M X s t = ∑ Y ∈ (lower M X).erase X, (s - t) ^ (M.rk X - M.rk Y - 1) *
      (if Y = ∅ then 1 else t) * flagsH M Y s t := by
  unfold flagsH
  rw [strongInductionOn_eq, if_neg hne, ← sum_attach ((lower M X).erase X)]

theorem atHead (hne : X ≠ ∅) : flagsH M X 1 0 = 1 := by
  rw [flags_rec M hne, sum_eq_single_of_mem ∅ ((proper_mem M).mpr
    ⟨Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _, Ne.symm hne⟩, M.empty⟩)]
  · simp [flags_base]
  · intro Y _ n
    simp [n]

/-- Zeta transform version of the recursion. -/
def weighted (s t z : ℤ) (A : Finset α) : ℤ :=
  (if A = ∅ then 1 else z) * flagsH M A s t

theorem transform (hc : M.cl X = X) (s t : ℤ) :
    weighted M s t s X =
      ∑ Y ∈ lower M X, (s - t) ^ (M.rk X - M.rk Y) * weighted M s t t Y := by
  rw [← sum_erase_add _ _ ((lo_mem M).mpr ⟨Subset.rfl, hc⟩), Nat.sub_self, pow_zero, one_mul]
  by_cases he : X = ∅
  · subst X
    have hk : lower M ∅ = {∅} := by ext A; simp [lo_mem]; grind [M.empty]
    simp [hk, weighted]
  rw [← sub_eq_iff_eq_add, show weighted M s t s X - weighted M s t t X =
    (s - t) * flagsH M X s t by simp [weighted, he, sub_mul], flags_rec M he, mul_sum]
  refine sum_congr rfl fun Y hy => ?_
  obtain ⟨hlt, hcy⟩ := (proper_mem M).mp hy
  have hr := M.strict hcy hc hlt
  rw [show M.rk X - M.rk Y = (M.rk X - M.rk Y - 1) + 1 by omega]
  simp only [Nat.add_sub_cancel, pow_succ, weighted]
  ring

theorem signs {m n : ℕ} (h : n ≤ m) :
    (-1 : ℤ)^m * (-1 : ℤ)^(m-n) = (-1 : ℤ)^n := by
  rw [← pow_add, show m + (m - n) = 2 * (m - n) + n by omega, pow_add, pow_mul]
  norm_num

def moeb (A : Finset α) : ℤ := (-1 : ℤ) ^ M.rk A * flagsH M A 0 1

theorem mobius (hc : M.cl X = X) (he : X ≠ ∅) :
    ∑ Y ∈ lower M X, moeb M Y = 0 := by
  have h := transform M hc 0 1
  rw [show weighted M 0 1 0 X = 0 by simp [weighted, he], zero_sub] at h
  rw [← mul_zero ((-1 : ℤ) ^ M.rk X), h, mul_sum]
  refine sum_congr rfl fun Y hy => ?_
  obtain ⟨h1, h2⟩ := (lo_mem M).mp hy
  have hr : M.rk Y ≤ M.rk X := by
    rcases eq_or_ne Y X with rfl | hn
    · exact le_rfl
    exact (M.strict h2 hc (Finset.ssubset_iff_subset_ne.mpr ⟨h1, hn⟩)).le
  rw [← mul_assoc, signs hr]
  simp [moeb, weighted]

/-- Group the lower flats by joining one chosen point. -/
def bucket (a : α) (B : Finset α) : Finset (Finset α) :=
  (lower M B).filter fun Y => M.cl (insert a Y) = B

theorem mem_bucket {a : α} :
    Y ∈ bucket M a X ↔ M.cl Y = Y ∧ M.cl (insert a Y) = X := by
  rw [bucket, mem_filter, lo_mem]
  constructor
  · exact fun h => ⟨h.1.2, h.2⟩
  · rintro ⟨hc, hi⟩
    exact ⟨⟨hi ▸ (subset_insert a Y).trans (M.ext _), hc⟩, hi⟩

theorem bucket_sub {a : α} (hy : Y ∈ bucket M a X) : Y ⊆ X :=
  ((lo_mem M).mp (mem_filter.mp hy).1).1

theorem weisner (hc : M.cl X = X) {a : α} (ha : a ∈ X) :
    ∑ Y ∈ bucket M a X, moeb M Y = 0 := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    let I := (lower M X).filter (fun B => a ∈ B)
    have top : X ∈ I := mem_filter.mpr ⟨(lo_mem M).mpr ⟨Subset.rfl, hc⟩, ha⟩
    have hm : ∀ Y ∈ lower M X, M.cl (insert a Y) ∈ I := by
      intro Y hy
      have hy' := (lo_mem M).mp hy
      exact mem_filter.mpr ⟨(lo_mem M).mpr ⟨(M.mono (insert_subset ha hy'.1)).trans
        (le_of_eq hc), M.idem _⟩, M.ext _ (mem_insert_self _ _)⟩
    have hz : ∑ B ∈ I, ∑ Y ∈ bucket M a B, moeb M Y = 0 := by
      rw [← mobius M hc (ne_empty_of_mem ha),
        ← sum_fiberwise_of_maps_to (g := fun Y => M.cl (insert a Y)) hm]
      refine sum_congr rfl fun B hB => sum_congr ?_ (fun _ _ => rfl)
      have hb := ((lo_mem M).mp (mem_filter.mp hB).1).1
      ext Y
      rw [mem_bucket, mem_filter, lo_mem]
      exact ⟨fun h => ⟨⟨(bucket_sub M ((mem_bucket M).mpr h)).trans hb, h.1⟩, h.2⟩,
        fun h => ⟨h.1.2, h.2⟩⟩
    rw [sum_eq_single_of_mem X top] at hz
    · exact hz
    · intro B hB hn
      obtain ⟨hb, ha'⟩ := mem_filter.mp hB
      obtain ⟨hl, hc'⟩ := (lo_mem M).mp hb
      exact ih B (Finset.ssubset_iff_subset_ne.mpr ⟨hl, hn⟩) hc' ha'

def avoiding (a : α) (X : Finset α) := (bucket M a X).erase X

theorem avoid_mem {a : α} :
    Y ∈ avoiding M a X ↔ M.cl Y = Y ∧ a ∉ Y ∧ M.cl (insert a Y) = X ∧ Y ≠ X := by
  rw [avoiding, mem_erase, mem_bucket]
  constructor
  · rintro ⟨hne, hf, he⟩
    refine ⟨hf, fun h => hne ?_, he, hne⟩
    rwa [insert_eq_of_mem h, hf] at he
  · exact fun h => ⟨h.2.2.2, h.1, h.2.2.1⟩

theorem endpoint (hc : M.cl X = X) {a : α} (ha : a ∈ X) :
    flagsH M X 0 1 = ∑ Y ∈ avoiding M a X, flagsH M Y 0 1 := by
  have h := weisner M hc ha
  have hx : X ∈ bucket M a X := (mem_bucket M).mpr ⟨hc, by rw [insert_eq_of_mem ha, hc]⟩
  rw [← sum_erase_add _ _ hx] at h
  have e : ∑ Y ∈ (bucket M a X).erase X, moeb M Y =
      -((-1 : ℤ)^M.rk X * ∑ Y ∈ avoiding M a X, flagsH M Y 0 1) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun Y hY => ?_
    obtain ⟨hcy, hn, he, _⟩ := (avoid_mem M).mp hY
    have hr := M.step hcy hn
    rw [he] at hr
    rw [hr, pow_succ, moeb]
    ring
  rw [e, moeb, neg_add_eq_zero] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0)) h.symm

/-- Any closed subset avoiding a can be extended to a complement of a. -/
theorem extend_controls (hc : M.cl X = X) {a : α} (ha : a ∈ X) (hsub : Y ⊆ X)
    (hy : M.cl Y = Y) (hn : a ∉ Y)
    {D : Finset α} (hD : M.cl (insert a D) = X) :
    ∃ Z ∈ avoiding M a X, Y ⊆ Z ∧ M.rk Z ≤ (Z ∩ D).card + M.rk Y := by
  let C := (lower M X).filter (fun Z => Y ⊆ Z ∧ a ∉ Z ∧ M.rk Z ≤ (Z ∩ D).card + M.rk Y)
  have hm : Y ∈ C := mem_filter.mpr ⟨(lo_mem M).mpr ⟨hsub, hy⟩, Subset.rfl, hn, Nat.le_add_left _ _⟩
  obtain ⟨Z,hz,hmax⟩ := exists_max_image C M.rk ⟨Y,hm⟩
  obtain ⟨hz', hle, hnz, hrank⟩ := mem_filter.mp hz
  obtain ⟨hsubz, hcz⟩ := (lo_mem M).mp hz'
  refine ⟨Z, (avoid_mem M).mpr ⟨hcz, hnz, ?_, fun h => hnz (h.symm ▸ ha)⟩, hle, hrank⟩
  have hux : M.cl (insert a Z) ⊆ X :=
    (M.mono (insert_subset ha hsubz)).trans (le_of_eq hc)
  apply Subset.antisymm hux
  suffices hs : D ⊆ M.cl (insert a Z) by
    have e := M.mono (insert_subset (M.ext _ (mem_insert_self a Z)) hs)
    rwa [hD, M.idem] at e
  intro b hbD
  have hb : b ∈ X := hD ▸ M.ext (insert a D) (mem_insert_of_mem hbD)
  by_contra hnb
  have hbz : b ∉ Z := fun h => hnb (M.ext _ (mem_insert_of_mem h))
  have hzv := (subset_insert b Z).trans (M.ext _)
  have hbv := M.ext (insert b Z) (mem_insert_self b Z)
  have hvx := (M.mono (insert_subset hb hsubz)).trans (le_of_eq hc)
  have hv : a ∉ M.cl (insert b Z) := by
    intro hav
    have huv := (M.mono (insert_subset hav hzv)).trans (le_of_eq (M.idem _))
    have hlt := M.strict (M.idem _) (M.idem _) (Finset.ssubset_iff_subset_ne.mpr
      ⟨huv, fun e => hnb (e.symm ▸ hbv)⟩)
    rw [M.step hcz hnz, M.step hcz hbz] at hlt
    exact lt_irrefl _ hlt
  have ht' : insert b (Z ∩ D) ⊆ M.cl (insert b Z) ∩ D :=
    insert_subset (mem_inter.mpr ⟨hbv, hbD⟩)
      (fun _ h => mem_inter.mpr ⟨hzv (mem_inter.mp h).1, (mem_inter.mp h).2⟩)
  have hn' : b ∉ Z ∩ D := fun h => hbz (mem_inter.mp h).1
  have hsize := card_le_card ht'
  rw [card_insert_of_notMem hn'] at hsize
  have hmv : M.cl (insert b Z) ∈ C := mem_filter.mpr
    ⟨(lo_mem M).mpr ⟨hvx, M.idem _⟩, hle.trans hzv, hv, by rw [M.step hcz hbz]; omega⟩
  have ht := hmax _ hmv
  rw [M.step hcz hbz] at ht
  omega

theorem extend_avoiding (hc : M.cl X = X) {a : α} (ha : a ∈ X) (hsub : Y ⊆ X)
    (hy : M.cl Y = Y) (hn : a ∉ Y) : ∃ Z ∈ avoiding M a X, Y ⊆ Z := by
  obtain ⟨Z,hZ,hl,_⟩ := extend_controls M hc ha hsub hy hn (D := X)
    (by rw [insert_eq_of_mem ha, hc])
  exact ⟨Z,hZ,hl⟩

theorem positive_last (hc : M.cl X = X) : 1 ≤ flagsH M X 0 1 := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases eq_or_ne X ∅ with rfl | hn
    · rw [flags_base]
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hn
    obtain ⟨Z, hz, _⟩ := extend_avoiding M hc ha (empty_subset _) M.empty (notMem_empty a)
    rw [endpoint M hc ha]
    have hZ : ∀ Y ∈ avoiding M a X, 1 ≤ flagsH M Y 0 1 := by
      intro Y hY
      obtain ⟨hne, hby⟩ := mem_erase.mp hY
      exact ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨bucket_sub M hby, hne⟩)
        ((mem_bucket M).mp hby).1
    exact (hZ _ hz).trans (single_le_sum (fun Y hY => le_trans (by decide : (0 : ℤ) ≤ 1)
      (hZ Y hY)) hz)

theorem only_one (hc : M.cl X = X) (h1 : flagsH M X 0 1 = 1) {a : α} (ha : a ∈ X)
    {B D : Finset α} (hb : B ∈ avoiding M a X) (hd : D ∈ avoiding M a X) : B = D := by
  have hl : ∀ Y ∈ avoiding M a X, 1 ≤ flagsH M Y 0 1 := by
    intro Y hY
    exact positive_last M ((avoid_mem M).mp hY).1
  have h2 := sum_le_sum hl
  rw [← endpoint M hc ha, h1, sum_const, nsmul_eq_mul, mul_one] at h2
  have h3 : (avoiding M a X).card ≤ 1 := by exact_mod_cast h2
  exact card_le_one.mp h3 B hb D hd

theorem all_closed (hc : M.cl X = X) (h1 : flagsH M X 0 1 = 1) (hsub : Y ⊆ X) :
    M.cl Y = Y := by
  apply Subset.antisymm _ (M.ext _)
  intro a ha
  by_contra hn
  have hx := (M.mono hsub).trans (le_of_eq hc) ha
  obtain ⟨Z,hz,_⟩ := extend_avoiding M hc hx (empty_subset _) M.empty (notMem_empty a)
  obtain ⟨hcZ, hnZ, _⟩ := (avoid_mem M).mp hz
  have hyz : Y ⊆ Z := by
    intro b hb
    have hne : a ≠ b := fun e => hn (e.symm ▸ hb)
    obtain ⟨U, hu, hu'⟩ := extend_avoiding M hc hx (singleton_subset_iff.mpr (hsub hb))
      (M.point b) (by simpa using hne)
    rw [only_one M hc h1 hx hu hz] at hu'
    exact singleton_subset_iff.mp hu'
  exact hnZ ((M.mono hyz).trans (le_of_eq hcZ) ha)

/-- Binomial transform on the Boolean lattice. -/
def shiftBy (z : ℤ) (f : Finset α → ℤ) (A : Finset α) : ℤ :=
  ∑ B ∈ A.powerset, z ^ (A.card - B.card) * f B

theorem shift_point (z : ℤ) (f : Finset α → ℤ) {a : α} (hn : a ∉ X) :
    shiftBy z f (insert a X) =
      z * shiftBy z f X + shiftBy z (fun B => f (insert a B)) X := by
  unfold shiftBy
  rw [sum_powerset_insert hn, card_insert_of_notMem hn, mul_sum]
  congr 1
  · refine sum_congr rfl fun B hB => ?_
    have hle := card_le_card (mem_powerset.mp hB)
    rw [show X.card + 1 - B.card = X.card - B.card + 1 by omega, pow_succ]
    ring
  · refine sum_congr rfl fun B hB => ?_
    rw [card_insert_of_notMem (fun h => hn (mem_powerset.mp hB h)), Nat.add_sub_add_right]

theorem shift_inverse (z : ℤ) (f : Finset α → ℤ) (A : Finset α) :
    shiftBy (-z) (shiftBy z f) A = f A := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [shiftBy]
  | @insert a A hn ih =>
    rw [shift_point _ _ hn]
    have hs : shiftBy (-z) (fun B => shiftBy z f (insert a B)) A =
        z * shiftBy (-z) (shiftBy z f) A +
        shiftBy (-z) (shiftBy z (fun B => f (insert a B))) A := by
      unfold shiftBy
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun B hB => ?_
      have e := shift_point z f (show a ∉ B from fun h => hn (mem_powerset.mp hB h))
      unfold shiftBy at e
      dsimp only
      rw [e]
      ring
    rw [hs, ih (fun B => f (insert a B))]
    ring

theorem bool_rank (hB : ∀ Z ⊆ X, M.cl Z = Z) : M.rk X = X.card := by
  induction X using Finset.induction_on with
  | empty => simp [M.zero]
  | @insert a A hn ih =>
    have hA := hB A (subset_insert a A)
    have hr := M.step hA hn
    rw [hB _ Subset.rfl] at hr
    rw [hr, card_insert_of_notMem hn, ih (fun Z hZ => hB Z (hZ.trans (subset_insert a A)))]

theorem bool_transform (hB : ∀ Z ⊆ X, M.cl Z = Z) (s t : ℤ) :
    weighted M s t s X = shiftBy (s - t) (weighted M s t t) X := by
  have hl : lower M X = X.powerset := by
    ext Y
    rw [lo_mem, mem_powerset, and_iff_left_of_imp (hB Y)]
  rw [transform M (hB _ Subset.rfl), hl, bool_rank M hB]
  exact sum_congr rfl fun Y hY => by
    rw [bool_rank M (fun Z hZ => hB Z (hZ.trans (mem_powerset.mp hY)))]

theorem inverse_transform (hB : ∀ Z ⊆ X, M.cl Z = Z) (s t : ℤ) :
    weighted M s t t X = shiftBy (t - s) (weighted M s t s) X := by
  rw [← shift_inverse (s - t) (weighted M s t t) X, neg_sub]
  refine sum_congr rfl fun Y hY => ?_
  rw [bool_transform M (fun Z hZ => hB Z (hZ.trans (mem_powerset.mp hY)))]

theorem bool_symmetric (hB : ∀ Z ⊆ X, M.cl Z = Z) (s t : ℤ) :
    flagsH M X s t = flagsH M X t s := by
  rcases eq_or_ne t s with rfl | hn
  · rfl
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases eq_or_ne X ∅ with rfl | he
    · rw [flags_base, flags_base]
    have e1 := inverse_transform M hB s t
    have e2 := bool_transform M hB t s
    have eq : weighted M s t t X - weighted M s t s X =
        weighted M t s t X - weighted M t s s X := by
      rw [e1, e2]
      unfold shiftBy
      rw [← sum_erase_add _ _ (mem_powerset_self X), ← sum_erase_add _ _ (mem_powerset_self X)]
      simp only [Nat.sub_self, pow_zero, one_mul, add_sub_cancel_right]
      refine sum_congr rfl fun Y hY => ?_
      obtain ⟨hy,hys⟩ := mem_erase.mp hY
      have hs := mem_powerset.mp hys
      unfold weighted
      rw [ih Y (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hy⟩) (fun Z hZ => hB Z (hZ.trans hs))]
    simp only [weighted, if_neg he, ← sub_mul] at eq
    exact mul_left_cancel₀ (sub_ne_zero.mpr hn) eq

theorem flag_mem {F : Finset (Finset α)} :
    F ∈ bergman M X ↔
      (∀ B ∈ F, B ≠ ∅ ∧ B ⊂ X ∧ M.cl B = B) ∧
      ∀ B ∈ F, ∀ D ∈ F, B ⊆ D ∨ D ⊆ B := by
  rw [bergman, mem_filter, mem_powerset]
  constructor
  · exact fun h => ⟨fun B hB => (mem_erase.mp (h.1 hB)).imp_right (proper_mem M).mp, h.2⟩
  · exact fun h => ⟨fun B hB => mem_erase.mpr ((h.1 B hB).imp_right (proper_mem M).mpr), h.2⟩

theorem flag_empty (X : Finset α) : ∅ ∈ bergman M X := by simp [flag_mem]

theorem flag_lower {F : Finset (Finset α)} (hf : F ∈ bergman M X) {G : Finset (Finset α)}
    (hg : G ⊆ F) : G ∈ bergman M X := by
  obtain ⟨h1,h2⟩ := (flag_mem M).mp hf
  exact (flag_mem M).mpr ⟨fun B hB => h1 _ (hg hB), fun B hB D hD => h2 _ (hg hB) _ (hg hD)⟩

theorem flag_add {F : Finset (Finset α)} (hf : F ∈ bergman M Y)
    (hy : Y ∈ (lower M X).erase X) (hn : Y ≠ ∅) :
    insert Y F ∈ bergman M X := by
  obtain ⟨hs,hc⟩ := (proper_mem M).mp hy
  obtain ⟨h1,h2⟩ := (flag_mem M).mp hf
  apply (flag_mem M).mpr
  constructor
  · intro B hB
    rcases mem_insert.mp hB with rfl | hB
    · exact ⟨hn,hs,hc⟩
    exact ⟨(h1 B hB).1, ssubset_trans (h1 B hB).2.1 hs, (h1 B hB).2.2⟩
  · intro B hB D hD
    rcases mem_insert.mp hB with rfl | hB1 <;> rcases mem_insert.mp hD with rfl | hD1
    · exact Or.inl Subset.rfl
    · exact Or.inr (h1 D hD1).2.1.1
    · exact Or.inl (h1 B hB1).2.1.1
    · exact h2 B hB1 D hD1

theorem flag_last {F : Finset (Finset α)} (hf : F ∈ bergman M X) (hn : F ≠ ∅) :
    ∃ Y ∈ (lower M X).erase X, Y ≠ ∅ ∧ Y ∈ F ∧ F.erase Y ∈ bergman M Y := by
  obtain ⟨h1,h2⟩ := (flag_mem M).mp hf
  obtain ⟨Y, hy, hmax⟩ := exists_max_image F Finset.card (nonempty_iff_ne_empty.mpr hn)
  refine ⟨Y, (proper_mem M).mpr (h1 Y hy).2, (h1 Y hy).1, hy, (flag_mem M).mpr ⟨?_,?_⟩⟩
  · intro B hB
    obtain ⟨hne,hB'⟩ := mem_erase.mp hB
    refine ⟨(h1 _ hB').1, Finset.ssubset_iff_subset_ne.mpr ⟨?_, hne⟩, (h1 _ hB').2.2⟩
    rcases h2 B hB' Y hy with hle | hge
    · exact hle
    exact (hne (eq_of_subset_of_card_le hge (hmax B hB')).symm).elim
  · exact fun B hB D hD => h2 B (mem_erase.mp hB).2 D (mem_erase.mp hD).2

theorem nonzero_rank (hc : M.cl X = X) (hne : X ≠ ∅) : 0 < M.rk X := by
  rw [← M.zero]
  exact M.strict M.empty hc (Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _, Ne.symm hne⟩)

theorem flags_size (hc : M.cl X = X) {F : Finset (Finset α)} (hf : F ∈ bergman M X) :
    F.card ≤ M.rk X - 1 := by
  induction X using Finset.strongInductionOn generalizing F with
  | _ X ih =>
    rcases eq_or_ne F ∅ with rfl | hn
    · simp
    obtain ⟨Y,hY,hnY,hmem,herase⟩ := flag_last M hf hn
    obtain ⟨hs,hcY⟩ := (proper_mem M).mp hY
    have hr := M.strict hcY hc hs
    have hr' := nonzero_rank M hcY hnY
    have hl := ih Y hs hcY herase
    have he := card_erase_add_one hmem
    omega

theorem flag_lt {F : Finset (Finset α)} (hf : F ∈ bergman M X) : X ∉ F := by
  intro h
  exact (Finset.ssubset_iff_subset_ne.mp (((flag_mem M).mp hf).1 X h).2.1).2 rfl

theorem flag_up {F : Finset (Finset α)} (hf : F ∈ bergman M X) (h : Y ∈ insert X F) :
    Y ⊆ X := by
  rcases mem_insert.mp h with rfl | h
  · exact Subset.rfl
  exact (((flag_mem M).mp hf).1 Y h).2.1.1

theorem sum_flags (X : Finset α) (f : Finset (Finset α) → ℤ) :
    ∑ F ∈ (bergman M X).erase ∅, f F =
      ∑ Y ∈ ((lower M X).erase X).erase ∅, ∑ F ∈ bergman M Y, f (insert Y F) := by
  rw [sum_sigma']
  symm
  apply sum_bij (fun p _ => insert p.1 p.2)
  · intro p hp
    obtain ⟨hY, hF⟩ := mem_sigma.mp hp
    obtain ⟨hne,hy⟩ := mem_erase.mp hY
    exact mem_erase.mpr ⟨insert_ne_empty _ _, flag_add M hF hy hne⟩
  · rintro ⟨Y,F⟩ hy ⟨Z,G⟩ hz heq
    have hF : F ∈ bergman M Y := (mem_sigma.mp hy).2
    have hG : G ∈ bergman M Z := (mem_sigma.mp hz).2
    change insert Y F = insert Z G at heq
    have eq : Y = Z := Subset.antisymm
      (flag_up M hG (heq ▸ mem_insert_self Y F))
      (flag_up M hF (heq.symm ▸ mem_insert_self Z G))
    subst Z
    have e := congrArg (fun T => T.erase Y) heq
    simp only [erase_insert (flag_lt M hF), erase_insert (flag_lt M hG)] at e
    rw [e]
  · intro F hF
    obtain ⟨hn,hf⟩ := mem_erase.mp hF
    obtain ⟨Y,hY,hne,hy,hEr⟩ := flag_last M hf hn
    exact ⟨⟨Y, F.erase Y⟩, mem_sigma.mpr ⟨mem_erase.mpr ⟨hne,hY⟩, hEr⟩, insert_erase hy⟩
  · exact fun _ _ => rfl

theorem h_from_chains (hc : M.cl X = X) (he : X ≠ ∅) (s t : ℤ) :
    flagsH M X s t = fanH (bergman M X) (M.rk X - 1) s t := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have hem : ∅ ∈ (lower M X).erase X := (proper_mem M).mpr
      ⟨Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _, Ne.symm he⟩, M.empty⟩
    rw [flags_rec M he, ← sum_erase_add _ _ hem, fanH,
      ← sum_erase_add _ _ (flag_empty M X), sum_flags]
    congr 1
    · refine sum_congr rfl fun Y hY => ?_
      obtain ⟨hn, hY'⟩ := mem_erase.mp hY
      obtain ⟨hle, hcy⟩ := (proper_mem M).mp hY'
      rw [ih Y hle hcy hn, fanH, mul_sum, if_neg hn]
      refine sum_congr rfl fun F hF => ?_
      have hlt := M.strict hcy hc hle
      have hpos := nonzero_rank M hcy hn
      have hsize := flags_size M hcy hF
      rw [card_insert_of_notMem (flag_lt M hF), pow_succ,
        show M.rk X - 1 - (F.card + 1) =
          M.rk X - M.rk Y - 1 + (M.rk Y - 1 - F.card) by omega, pow_add]
      ring
    · simp [M.zero, flags_base]

/-- A sharp lower bound for the last h-number. -/
theorem bound (hc : M.cl X = X) : (X.card : ℤ) + 1 ≤ flagsH M X 0 1 + M.rk X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases eq_or_ne X ∅ with rfl | hn
    · simp [M.zero, flags_base]
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hn
    obtain ⟨D,hD,_⟩ := extend_avoiding M hc ha (empty_subset _) M.empty (notMem_empty a)
    have hr (Y : Finset α) (hY : Y ∈ avoiding M a X) :
        (Y.card : ℤ) + 1 ≤ flagsH M Y 0 1 + M.rk Y := by
      obtain ⟨he,hb⟩ := mem_erase.mp hY
      exact ih Y (Finset.ssubset_iff_subset_ne.mpr ⟨bucket_sub M hb,he⟩)
        ((mem_bucket M).mp hb).1
    obtain ⟨hcD,hna,hgen,_⟩ := (avoid_mem M).mp hD
    have hrD := hr D hD
    have hs := M.step hcD hna
    rw [hgen] at hs
    let U := (avoiding M a X).erase D
    let G := U.filter (fun Z => M.rk Z ≤ (Z ∩ D).card + 1)
    have hcover : X.erase a \ D ⊆ G.biUnion (fun Z => Z \ D) := by
      intro b hb
      obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
      obtain ⟨hne,hbx⟩ := mem_erase.mp hb1
      obtain ⟨Z,hz,hbz,hctrl⟩ := extend_controls M hc ha (singleton_subset_iff.mpr hbx)
        (M.point b) (by simpa using Ne.symm hne) hgen
      have hpt := M.step M.empty (notMem_empty b)
      rw [insert_empty_eq, M.point, M.zero] at hpt
      rw [hpt, zero_add] at hctrl
      have hm := singleton_subset_iff.mp hbz
      have he : Z ≠ D := fun e => hb2 (e ▸ hm)
      exact mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨mem_erase.mpr ⟨he,hz⟩,hctrl⟩,
        mem_sdiff.mpr ⟨hm,hb2⟩⟩
    have hcount := (card_le_card hcover).trans card_biUnion_le
    have hsum : ((X.erase a \ D).card : ℤ) ≤ ∑ Z ∈ U, flagsH M Z 0 1 := by
      calc
        _ ≤ ∑ Z ∈ G, ((Z \ D).card : ℤ) := by exact_mod_cast hcount
        _ ≤ ∑ Z ∈ G, flagsH M Z 0 1 := by
          refine sum_le_sum fun Z hZ => ?_
          obtain ⟨hu,hctrl⟩ := mem_filter.mp hZ
          have hrZ := hr Z (mem_erase.mp hu).2
          have hadd := card_sdiff_add_card_inter Z D
          omega
        _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Z hZ _ => ?_
          have hz := positive_last M ((avoid_mem M).mp (mem_erase.mp hZ).2).1
          omega
    have hdx : D ⊆ X.erase a := by
      intro b hb
      exact mem_erase.mpr ⟨fun e => hna (e ▸ hb), bucket_sub M (mem_erase.mp hD).2 hb⟩
    rw [card_sdiff_of_subset hdx] at hsum
    have hs1 := card_le_card hdx
    have hs2 := card_erase_add_one ha
    rw [endpoint M hc ha, ← sum_erase_add _ _ hD]
    unfold U at hsum
    omega

theorem symmetry : ∀ (α : Type*),
    (∀ (K : Finset (Finset α)) (d : ℕ), Faces K d →
      (∀ n : ℕ, d ≤ n → ∀ q : ℤ, orbitE K n q = (q - 1) ^ (n - d) * fanH K d q 1) ∧
      ((∀ s t : ℤ, fanH K d s t = fanH K d t s) ↔ linkTest K d)) ∧
    (∀ (M : Geometry α) (X : Finset α), M.cl X = X → X ≠ ∅ →
      Faces (bergman M X) (M.rk X - 1) ∧
      (X.card : ℤ) + 1 ≤ fanH (bergman M X) (M.rk X - 1) 0 1 + M.rk X ∧
      ((∀ s t : ℤ, fanH (bergman M X) (M.rk X - 1) s t =
          fanH (bergman M X) (M.rk X - 1) t s) ↔
        ∀ Y ⊆ X, M.cl Y = Y)) := by
  intro ι
  constructor
  · exact fun _ _ hK => ⟨fun _ hn => orbitFormula hK hn, checkLinks hK⟩
  intro N A hc he
  refine ⟨⟨flag_empty N A, fun _ hf => flags_size N hc hf,
           fun _ hf _ hg => flag_lower N hf hg⟩, ?_, ?_⟩
  · rw [← h_from_chains N hc he]
    exact bound N hc
  · simp only [← h_from_chains N hc he]
    constructor
    · intro h B hs
      exact all_closed N hc ((h 0 1).trans (atHead N he)) hs
    · exact bool_symmetric N

end
end OMA.S_mo_498132

open OMA.S_mo_498132

theorem OMA.solution : type_of% @OMA.S_mo_498132.main := by
  exact symmetry
