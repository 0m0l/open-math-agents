import OMAStatements.S_mo_320200
import Mathlib

namespace OMA.Aux87
open Set

lemma modk {x y k L : ℕ} (h : x % 2 ^ L = y % 2 ^ L) (hk : k ≤ L) : x % 2 ^ k = y % 2 ^ k := by
  have hd : 2 ^ k ∣ 2 ^ L := pow_dvd_pow 2 hk
  rw [← Nat.mod_mod_of_dvd x hd, ← Nat.mod_mod_of_dvd y hd, h]

def ND (S : Set ℕ) : Prop :=
  ∀ a j, ∃ b k, j ≤ k ∧ b % 2 ^ j = a % 2 ^ j ∧ ∀ x, x % 2 ^ k = b % 2 ^ k → x ∉ S

def PP (S : Set ℕ) (k L : ℕ) : Prop :=
  ∀ a, ∃ b, b % 2 ^ k = a % 2 ^ k ∧ ∀ x, x % 2 ^ L = b % 2 ^ L → x ∉ S

lemma PP_mono {S : Set ℕ} {k L L' : ℕ} (h : PP S k L) (hL : L ≤ L') : PP S k L' := by
  intro a; obtain ⟨b, hb, hx⟩ := h a
  exact ⟨b, hb, fun x hx' => hx x (modk hx' hL)⟩

lemma PP_anti {S : Set ℕ} {k k' L : ℕ} (h : PP S k' L) (hk : k ≤ k') : PP S k L := by
  intro a; obtain ⟨b, hb, hx⟩ := h a
  exact ⟨b, modk hb hk, hx⟩

lemma exPP {S : Set ℕ} (hS : ND S) (k : ℕ) : ∃ L, k ≤ L ∧ PP S k L := by
  have : ∀ n, ∃ L, k ≤ L ∧ ∀ a < n, ∃ b, b % 2 ^ k = a % 2 ^ k ∧
      ∀ x, x % 2 ^ L = b % 2 ^ L → x ∉ S := by
    intro n
    induction n with
    | zero => exact ⟨k, le_rfl, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨L1, hL1, h1⟩ := ih
      obtain ⟨b, k2, hk2, hb, hx⟩ := hS n k
      refine ⟨max L1 k2, le_trans hL1 (le_max_left _ _), fun a ha => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | ha
      · obtain ⟨b', hb', hx'⟩ := h1 a ha
        exact ⟨b', hb', fun x h => hx' x (modk h (le_max_left _ _))⟩
      · subst ha
        exact ⟨b, hb, fun x h => hx x (modk h (le_max_right _ _))⟩
  obtain ⟨L, hL, h⟩ := this (2 ^ k)
  refine ⟨L, hL, fun a => ?_⟩
  obtain ⟨b, hb, hx⟩ := h (a % 2 ^ k) (Nat.mod_lt _ (by positivity))
  exact ⟨b, by rw [hb, Nat.mod_mod], hx⟩

open Classical in
noncomputable def gg (S : Set ℕ) (k : ℕ) : ℕ :=
  if h : ND S then Nat.find (exPP h k) else k

lemma gg_spec {S : Set ℕ} (hS : ND S) (k : ℕ) : k ≤ gg S k ∧ PP S k (gg S k) := by
  classical
  unfold gg; rw [dif_pos hS]; exact Nat.find_spec (exPP hS k)

lemma gg_ge (S : Set ℕ) (k : ℕ) : k ≤ gg S k := by
  classical
  by_cases hS : ND S
  · exact (gg_spec hS k).1
  · unfold gg; rw [dif_neg hS]

lemma gg_mono (S : Set ℕ) {k k' : ℕ} (h : k ≤ k') : gg S k ≤ gg S k' := by
  classical
  by_cases hS : ND S
  · unfold gg; rw [dif_pos hS, dif_pos hS]
    exact Nat.find_mono fun L hL => ⟨le_trans h hL.1, PP_anti hL.2 h⟩
  · unfold gg; rw [dif_neg hS, dif_neg hS]; exact h

noncomputable def FF (S : Set ℕ) (n r : ℕ) : ℕ := (gg S)^[r] n

lemma FF_succ (S : Set ℕ) (n r : ℕ) : FF S n (r + 1) = gg S (FF S n r) := by
  unfold FF; rw [Function.iterate_succ_apply']

lemma FF_mono (S : Set ℕ) (n : ℕ) {r r' : ℕ} (h : r ≤ r') : FF S n r ≤ FF S n r' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [FF_succ]; exact le_trans ih (gg_ge _ _)

noncomputable def TT (S : Set ℕ) (n : ℕ) : ℕ := FF S n n

theorem greedy {ι : Type} [DecidableEq ι] (S : ι → Set ℕ) (hS : ∀ i, ND (S i)) (n : ℕ) :
    ∀ (m : ℕ) (J : Finset ι), J.card = m → ∀ r d a, r + m ≤ n → (∀ j ∈ J, d ≤ FF (S j) n r) →
      ∃ x, x % 2 ^ d = a % 2 ^ d ∧ ∀ j ∈ J, ∀ y, y % 2 ^ TT (S j) n = x % 2 ^ TT (S j) n → y ∉ S j := by
  intro m
  induction m with
  | zero =>
    intro J hJ r d a _ _
    rw [Finset.card_eq_zero] at hJ; subst hJ
    exact ⟨a, rfl, by simp⟩
  | succ m ih =>
    intro J hJ r d a hrn hd
    have hne : J.Nonempty := by rw [← Finset.card_pos, hJ]; omega
    obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image J (fun j => FF (S j) n (r + 1)) hne
    obtain ⟨b, hb, hbx⟩ := (gg_spec (hS j0) d).2 a
    set d' := gg (S j0) d with hd'
    have hd'le : d' ≤ FF (S j0) n (r + 1) := by
      rw [FF_succ]; exact gg_mono _ (hd j0 hj0)
    obtain ⟨x, hx, hxJ⟩ := ih (J.erase j0) (by rw [Finset.card_erase_of_mem hj0, hJ]; rfl)
      (r + 1) d' b (by omega) (fun j hj => le_trans hd'le (hmin j (Finset.mem_of_mem_erase hj)))
    refine ⟨x, ?_, fun j hj y hy => ?_⟩
    · rw [modk hx (gg_spec (hS j0) d).1, hb]
    · by_cases hjj : j = j0
      · subst hjj
        apply hbx y
        have hT : d' ≤ TT (S j) n := le_trans hd'le (FF_mono _ _ (by omega))
        rw [modk hy hT, hx]
      · exact hxJ j (Finset.mem_erase.mpr ⟨hjj, hj⟩) y hy


open Filter Topology

def NDF := {N : ℕ → Set ℕ // ∀ n, ND (N n)}
abbrev II := (ℕ × ℕ × ℕ) ⊕ (NDF × ℕ)

def XX := Option (ℕ × ℕ)

def good (N : ℕ → Set ℕ) (m x : ℕ) : Prop :=
  ∀ y, y % 2 ^ TT (N m) m = x % 2 ^ TT (N m) m → y ∉ N m

def sett : II → Option (ℕ × ℕ) → Prop
  | Sum.inl (n, a, k), none => False
  | Sum.inl (n, a, k), some (m, x) => m = n ∧ x % 2 ^ k = a % 2 ^ k
  | Sum.inr (_, _), none => True
  | Sum.inr (N, M), some (m, x) => M ≤ m ∧ good N.1 m x

open Classical in
noncomputable def Φ (z : XX) : II → Bool := fun i => decide (sett i z)

abbrev pt (n x : ℕ) : XX := some (n, x)
abbrev pp : XX := none

noncomputable instance instTopXX : TopologicalSpace XX := TopologicalSpace.induced Φ inferInstance

lemma cont_Φ : Continuous Φ := continuous_induced_dom

lemma isClopen_sett (i : II) : IsClopen {z : XX | sett i z} := by
  classical
  have : {z : XX | sett i z} = Φ ⁻¹' ((fun f : II → Bool => f i) ⁻¹' {true}) := by
    ext z; show sett i z ↔ _; simp [Φ]
  rw [this]
  exact ((isClopen_discrete _).preimage (continuous_apply i)).preimage cont_Φ

lemma sett_nhds {i : II} {z : XX} (h : sett i z) : {z : XX | sett i z} ∈ 𝓝 z :=
  (isClopen_sett i).isOpen.mem_nhds h

lemma inj_Φ : Function.Injective Φ := by
  classical
  intro z z' h
  have key : ∀ i, sett i z ↔ sett i z' := fun i => by
    have := congrFun h i; simpa [Φ] using this
  rcases z with _ | ⟨m, x⟩ <;> rcases z' with _ | ⟨m', x'⟩
  · rfl
  · exact absurd ((key (Sum.inl (m', x', 0))).2 ⟨rfl, rfl⟩) (by simp [sett])
  · exact absurd ((key (Sum.inl (m, x, 0))).1 ⟨rfl, rfl⟩) (by simp [sett])
  · have h1 := (key (Sum.inl (m, x, x + x' + 1))).1 ⟨rfl, rfl⟩
    simp only [sett] at h1
    obtain ⟨rfl, h2⟩ := h1
    have hx : x < 2 ^ (x + x' + 1) := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hx' : x' < 2 ^ (x + x' + 1) := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at h2
    rw [h2]

instance : T3Space XX := (Topology.IsEmbedding.mk ⟨rfl⟩ inj_Φ).t3Space

lemma nhds_char {z : XX} {U : Set XX} (h : U ∈ 𝓝 z) :
    ∃ J : Finset II, {y : XX | ∀ i ∈ J, (sett i y ↔ sett i z)} ⊆ U := by
  classical
  rw [nhds_induced, mem_comap] at h
  obtain ⟨t, ht, hsub⟩ := h
  rw [nhds_pi, mem_pi'] at ht
  obtain ⟨J, s, hs, hJ⟩ := ht
  refine ⟨J, fun y hy => hsub (hJ fun i hi => ?_)⟩
  have h1 : Φ z i ∈ s i := mem_of_mem_nhds (hs i)
  have h2 : Φ y i = Φ z i := by simp only [Φ]; simp only [Φ, decide_eq_decide]; exact hy i hi
  show Φ y i ∈ s i
  rw [h2]; exact h1

noncomputable def depth (n : ℕ) : II → ℕ
  | Sum.inl (_, _, k) => k
  | Sum.inr (N, _) => TT (N.1 n) n

lemma basis_some (n x0 : ℕ) {U : Set XX} (h : U ∈ 𝓝 (pt n x0)) :
    ∃ k, ∀ x, x % 2 ^ k = x0 % 2 ^ k → pt n x ∈ U := by
  classical
  obtain ⟨J, hJ⟩ := nhds_char h
  refine ⟨J.sum (depth n), fun x hx => hJ fun i hi => ?_⟩
  have hd : depth n i ≤ J.sum (depth n) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  have hm := modk hx hd
  rcases i with ⟨n', a, k⟩ | ⟨N, M⟩
  · simp only [sett, depth] at hm ⊢; rw [hm]
  · simp only [sett, depth, good] at hm ⊢; rw [hm]

lemma cls_nhds (n x0 k : ℕ) : {z : XX | sett (Sum.inl (n, x0, k)) z} ∈ 𝓝 (pt n x0) :=
  sett_nhds (i := Sum.inl (n, x0, k)) (z := pt n x0) ⟨rfl, rfl⟩

lemma ND_empty : ND ∅ := fun a j => ⟨a, j, le_rfl, rfl, fun _ _ h => h⟩

def lev : II → ℕ
  | Sum.inl (n, _, _) => n + 1
  | Sum.inr (_, M) => M

theorem none_not_isolated : ¬ IsOpen ({pp} : Set XX) := by
  classical
  intro ho
  obtain ⟨J, hJ⟩ := nhds_char (ho.mem_nhds (mem_singleton pp))
  set n := J.sum lev + J.card with hn
  let S : II → Set ℕ := fun i => Sum.elim (fun _ => ∅) (fun q => q.1.1 n) i
  have hS : ∀ i, ND (S i) := by
    rintro (q | q)
    · exact ND_empty
    · exact q.1.2 n
  obtain ⟨x, -, hx⟩ := greedy S hS n J.card J rfl 0 0 0 (by omega) (fun _ _ => Nat.zero_le _)
  have : pt n x ∈ ({pp} : Set XX) := hJ fun i hi => by
    have hl : lev i ≤ J.sum lev := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    rcases i with ⟨n', a, k⟩ | ⟨N, M⟩
    · simp only [sett, lev] at hl ⊢; constructor
      · rintro ⟨h1, -⟩; omega
      · intro h; exact h.elim
    · simp only [sett, lev, iff_true] at hl ⊢
      exact ⟨by omega, hx _ hi⟩
  have h' : pt n x = pp := this
  exact Option.some_ne_none (n, x) h'

lemma two_pow_ne {x P : ℕ} (hP : 0 < P) : x % (2 * P) ≠ (x + P) % (2 * P) := by
  intro h
  have h1 : (x + P - x) % (2 * P) = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  rw [Nat.add_sub_cancel_left] at h1
  have := Nat.le_of_dvd hP (Nat.dvd_of_mod_eq_zero h1)
  omega

def Discr (D : Set XX) : Prop := ∀ d ∈ D, ∃ N, IsOpen N ∧ N ∩ D = {d}

theorem remote (D : Set XX) (hpD : pp ∉ D) (hD : Discr D) : pp ∉ closure D := by
  classical
  let N : ℕ → Set ℕ := fun n => {x | pt n x ∈ D}
  have hN : ∀ n, ND (N n) := by
    intro n a j
    by_cases h : ∃ x, x % 2 ^ j = a % 2 ^ j ∧ x ∈ N n
    · obtain ⟨x, hxa, hxN⟩ := h
      obtain ⟨O, hO, hOD⟩ := hD _ hxN
      have hxO : pt n x ∈ O := by
        have : pt n x ∈ O ∩ D := by rw [hOD]; rfl
        exact this.1
      obtain ⟨k0, hk0⟩ := basis_some n x (hO.mem_nhds hxO)
      set K := max k0 j
      refine ⟨x + 2 ^ K, K + 1, by omega, ?_, fun y hy hyN => ?_⟩
      · rw [← hxa]; refine modk ?_ (le_max_right k0 j)
        exact Nat.add_mod_right x _
      · have hyK : y % 2 ^ K = x % 2 ^ K := by
          have := modk hy (Nat.le_succ K); rw [this]; exact Nat.add_mod_right x _
        have hyO : pt n y ∈ O := hk0 y (modk hyK (le_max_left _ _))
        have : pt n y ∈ O ∩ D := ⟨hyO, hyN⟩
        rw [hOD] at this
        have hyx : y = x := by
          have := mem_singleton_iff.mp this
          exact (Prod.mk.inj (Option.some.inj this)).2
        subst hyx
        rw [pow_succ, mul_comm] at hy
        exact two_pow_ne (x := y) (Nat.two_pow_pos K) hy
    · push Not at h
      exact ⟨a, j, le_rfl, rfl, fun x hx => h x hx⟩
  intro hcl
  have hmem : {z : XX | sett (Sum.inr (⟨N, hN⟩, 0)) z} ∈ 𝓝 pp := sett_nhds trivial
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.mp hcl _ hmem
  rcases z with _ | ⟨m, x⟩
  · exact hpD hz2
  · simp only [sett, good] at hz1
    exact hz1.2 x rfl hz2


open OMA.S_mo_320200

lemma rprime_of {Y : Type} [TopologicalSpace Y] (f : Y → Y) (hf1 : ∀ y, f y ∈ nonIsolated Y)
    (hf2 : ∀ y ∈ nonIsolated Y, f y = y)
    (hc : ∀ y ∈ nonIsolated Y, ∀ V ∈ 𝓝 y, ∃ W ∈ 𝓝 y, ∀ z ∈ W, f z ∈ V) : IsRPrimeSpace Y := by
  intro _
  refine ⟨⟨f, continuous_iff_continuousAt.mpr fun y => ?_⟩, hf1, hf2⟩
  by_cases hy : y ∈ nonIsolated Y
  · rw [ContinuousAt, Filter.tendsto_def]
    intro V hV
    rw [hf2 y hy] at hV
    obtain ⟨W, hW, hWV⟩ := hc y hy V hV
    exact Filter.mem_of_superset hW hWV
  · have : IsOpen ({y} : Set Y) := by simpa [nonIsolated] using hy
    rw [ContinuousAt, (isOpen_singleton_iff_nhds_eq_pure y).mp this]
    exact tendsto_pure_nhds f y

section Hered
variable (S : Set XX)

def Qp (n x k : ℕ) : Prop :=
  ∃ t : S, t ∈ nonIsolated S ∧ ∃ y, t.val = pt n y ∧ y % 2 ^ k = x % 2 ^ k

lemma Qp_anti {n x k k' : ℕ} (h : Qp S n x k) (hk : k' ≤ k) : Qp S n x k' := by
  obtain ⟨t, ht, y, hy, hyx⟩ := h
  exact ⟨t, ht, y, hy, modk hyx hk⟩

open Classical in
lemma pick_aux {n x : ℕ} (h : Qp S n x 0 ∧ ∃ k, ¬ Qp S n x k) :
    Qp S n x (Nat.find h.2 - 1) := by
  have h1 : Nat.find h.2 ≠ 0 := by
    intro h0
    have := Nat.find_spec h.2
    rw [h0] at this; exact this h.1
  have := Nat.find_min h.2 (show Nat.find h.2 - 1 < Nat.find h.2 by omega)
  exact not_not.mp this

open Classical in
noncomputable def pick (s0 : S) (n x : ℕ) : S :=
  if h : Qp S n x 0 ∧ ∃ k, ¬ Qp S n x k then Classical.choose (pick_aux S h) else s0

lemma pick_mem (s0 : S) (hs0 : s0 ∈ nonIsolated S) (n x : ℕ) : pick S s0 n x ∈ nonIsolated S := by
  classical
  unfold pick
  split_ifs with h
  · exact (Classical.choose_spec (pick_aux S h)).1
  · exact hs0

open Classical in
lemma pick_spec (s0 : S) {n x K : ℕ} (hK : Qp S n x K) (hfin : ∃ k, ¬ Qp S n x k) :
    ∃ y, (pick S s0 n x).val = pt n y ∧ y % 2 ^ K = x % 2 ^ K := by
  have h : Qp S n x 0 ∧ ∃ k, ¬ Qp S n x k := ⟨Qp_anti S hK (Nat.zero_le _), hfin⟩
  have hKle : K ≤ Nat.find h.2 - 1 := by
    by_contra hc
    exact Nat.find_spec h.2 (Qp_anti S hK (by omega))
  unfold pick
  rw [dif_pos h]
  obtain ⟨-, y, hy, hyx⟩ := Classical.choose_spec (pick_aux S h)
  exact ⟨y, hy, modk hyx hKle⟩

open Classical in
noncomputable def rr (s0 : S) (z : S) : S :=
  if z ∈ nonIsolated S then z else Option.elim z.1 s0 (fun q => pick S s0 q.1 q.2)

lemma iso_fin {z : S} (hz : z ∉ nonIsolated S) {n x : ℕ} (hzv : z.val = pt n x) :
    ∃ k, ¬ Qp S n x k := by
  have ho : IsOpen ({z} : Set S) := by simpa [nonIsolated] using hz
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp ho
  have hzO : z.val ∈ O := by
    have : z ∈ Subtype.val ⁻¹' O := by rw [hOe]; rfl
    exact this
  rw [hzv] at hzO
  obtain ⟨K, hK⟩ := basis_some n x (hO.mem_nhds hzO)
  refine ⟨K, fun ⟨t, ht, y, hty, hyx⟩ => ?_⟩
  have : t ∈ Subtype.val ⁻¹' O := by
    show t.val ∈ O
    rw [hty]; exact hK y hyx
  rw [hOe] at this
  rw [mem_singleton_iff.mp this] at ht
  exact hz ht

theorem hered : IsHereditarilyRPrimeSpace XX := by
  classical
  intro S hne
  obtain ⟨s0, hs0⟩ := hne
  refine (rprime_of (rr S s0) ?_ ?_ ?_) ⟨s0, hs0⟩
  · intro z
    unfold rr
    split_ifs with hz
    · exact hz
    · rcases hzv : z.1 with _ | ⟨n, x⟩
      · exact hs0
      · exact pick_mem S s0 hs0 n x
  · intro z hz; unfold rr; rw [if_pos hz]
  · intro y hy V hV
    rw [nhds_subtype, mem_comap] at hV
    obtain ⟨V', hV', hVV'⟩ := hV
    rcases hyv : y.1 with _ | ⟨n, x0⟩
    · -- y is the special point
      let Iso : Set XX := Subtype.val '' {z : S | z ∉ nonIsolated S}
      have hD : Discr Iso := by
        rintro d ⟨z, hz, rfl⟩
        have ho : IsOpen ({z} : Set S) := by simpa [nonIsolated] using hz
        obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp ho
        refine ⟨O, hO, ?_⟩
        ext w; constructor
        · rintro ⟨hwO, z', hz', rfl⟩
          have : z' ∈ Subtype.val ⁻¹' O := hwO
          rw [hOe] at this
          rw [mem_singleton_iff.mp this]; rfl
        · intro hw; rw [mem_singleton_iff] at hw; subst hw
          refine ⟨?_, z, hz, rfl⟩
          have : z ∈ Subtype.val ⁻¹' O := by rw [hOe]; rfl
          exact this
      have hpI : pp ∉ Iso := by
        rintro ⟨z, hz, hzv⟩
        have : z = y := Subtype.ext (by rw [hzv, hyv])
        exact hz (this ▸ hy)
      have hcl := remote Iso hpI hD
      rw [mem_closure_iff_nhds] at hcl
      push Not at hcl
      obtain ⟨W0, hW0, hW0I⟩ := hcl
      have hyv' : (y : XX) = pp := hyv
      have hV'0 : V' ∈ 𝓝 pp := by rw [← hyv']; exact hV'
      refine ⟨Subtype.val ⁻¹' (V' ∩ W0), ?_, fun z hz => ?_⟩
      · rw [nhds_subtype]; refine preimage_mem_comap ?_
        rw [hyv]; exact inter_mem hV'0 hW0
      · have hzS : z ∈ nonIsolated S := by
          by_contra hc
          exact (hW0I ▸ (show z.val ∈ W0 ∩ Iso from ⟨hz.2, z, hc, rfl⟩) : z.val ∈ (∅ : Set XX))
        unfold rr; rw [if_pos hzS]
        exact hVV' hz.1
    · have hyv' : (y : XX) = pt n x0 := hyv
      obtain ⟨K, hK⟩ := basis_some n x0 (by rw [← hyv']; exact hV')
      refine ⟨Subtype.val ⁻¹' {z : XX | sett (Sum.inl (n, x0, K)) z}, ?_, fun z hz => ?_⟩
      · rw [nhds_subtype]; refine preimage_mem_comap ?_
        rw [hyv]; exact cls_nhds n x0 K
      · apply hVV'
        show (rr S s0 z).val ∈ V'
        rcases hzv : z.1 with _ | ⟨m, x⟩
        · have := hz; simp only [mem_preimage, mem_setOf_eq, hzv] at this
          exact this.elim
        · have hz' := hz; simp only [mem_preimage, mem_setOf_eq, hzv, sett] at hz'
          obtain ⟨rfl, hxx⟩ := hz'
          unfold rr
          split_ifs with hzS
          · rw [hzv]; exact hK x hxx
          · have hQ : Qp S m x K := ⟨y, hy, x0, hyv, hxx.symm⟩
            obtain ⟨y', hy', hy'x⟩ := pick_spec S s0 hQ (iso_fin S hzS hzv)
            simp only [hzv, Option.elim]
            rw [hy']; exact hK y' (hy'x.trans hxx)

end Hered


open OMA.S_mo_320200 Set Filter Topology

theorem semi_of_inj (X : Type) [TopologicalSpace X] [T1Space X] (e : X → ℕ)
    (he : Function.Injective e) : IsSemiStratifiable X := by
  refine ⟨fun n x => {x} ∪ {y | n < e y}, fun n x => ?_, fun F _ => ?_⟩
  · show {x} ∪ {y | n < e y} ∈ 𝓝 x
    refine IsOpen.mem_nhds ?_ (Or.inl rfl)
    have : ({x} ∪ {y | n < e y}) = ({y | e y ≤ n} \ {x})ᶜ := by
      ext y; simp only [mem_union, mem_singleton_iff, mem_setOf_eq, mem_compl_iff, mem_diff]
      constructor
      · rintro (h | h) ⟨h1, h2⟩
        · exact h2 h
        · omega
      · intro h; by_cases hy : y = x
        · exact Or.inl hy
        · right; by_contra h'; exact h ⟨by omega, hy⟩
    rw [this]
    rw [isOpen_compl_iff]
    apply Set.Finite.isClosed
    exact ((Set.finite_le_nat n).preimage he.injOn).subset diff_subset
  · ext p; simp only [mem_iInter, mem_iUnion]; constructor
    · intro hp n; exact ⟨p, hp, Or.inl rfl⟩
    · intro h; obtain ⟨x, hx, hpx⟩ := h (e p); rcases hpx with h1 | h1
      · rw [mem_singleton_iff] at h1; rw [h1]; exact hx
      · exact absurd (show e p < e p from h1) (lt_irrefl _)

theorem not_strat (X : Type) [TopologicalSpace X] [T1Space X] (p : X)
    (hp : ¬ IsOpen ({p} : Set X))
    (hunt : ∀ D : Set X, p ∉ D → (∀ d ∈ D, ∃ N, IsOpen N ∧ N ∩ D = {d}) → p ∉ closure D) :
    ¬ IsStratifiable X := by
  classical
  rintro ⟨U, hU, hUF⟩
  let V : ℕ → X → Set X := fun n x => ⋂ k ∈ Finset.range (n + 1), U k x
  have hV : ∀ n x, V n x ∈ 𝓝 x := fun n x =>
    (Finset.range (n + 1)).iInter_mem_sets.mpr fun k _ => hU k x
  have hVmono : ∀ m n x, m ≤ n → V n x ⊆ V m x := by
    intro m n x hmn z hz
    simp only [V, mem_iInter, Finset.mem_range] at hz ⊢
    exact fun k hk => hz k (by omega)
  have hVU : ∀ n x, V n x ⊆ U n x := by
    intro n x z hz
    simp only [V, mem_iInter, Finset.mem_range] at hz
    exact hz n (by omega)
  have key : ∀ F : Set X, IsClosed F → ∀ x ∉ F, ∃ n, x ∉ closure (⋃ y ∈ F, V n y) := by
    intro F hF x hx
    have h1 := hUF F hF
    have : x ∉ ⋂ n, closure (⋃ y ∈ F, U n y) := by rw [← h1]; exact hx
    simp only [mem_iInter, not_forall] at this
    obtain ⟨n, hn⟩ := this
    refine ⟨n, fun h => hn (closure_mono ?_ h)⟩
    exact iUnion₂_mono fun y _ => hVU n y
  let nn : X → Set X → ℕ := fun x W =>
    if h : ∃ n, x ∉ closure (⋃ y ∈ Wᶜ, V n y) then Nat.find h else 0
  let H : X → Set X → Set X := fun x W =>
    interior (V (nn x W) x) \ closure (⋃ y ∈ Wᶜ, V (nn x W) y)
  have hHo : ∀ x W, IsOpen (H x W) := fun x W => isOpen_interior.sdiff isClosed_closure
  have hHmem : ∀ x W, IsOpen W → x ∈ W → x ∈ H x W := by
    intro x W hW hx
    have hex : ∃ n, x ∉ closure (⋃ y ∈ Wᶜ, V n y) := key Wᶜ hW.isClosed_compl x (by simpa using hx)
    refine ⟨mem_interior_iff_mem_nhds.mpr (hV _ x), ?_⟩
    simp only [nn, dif_pos hex]
    exact Nat.find_spec hex
  have hHsub : ∀ x W, H x W ⊆ W := by
    intro x W z hz
    by_contra hzW
    apply hz.2
    apply subset_closure
    exact mem_biUnion (x := z) hzW (mem_of_mem_nhds (hV _ z))
  have hMN : ∀ x W y W', x ∉ W' → y ∉ W → (H x W ∩ H y W').Nonempty → False := by
    rintro x W y W' hxW' hyW ⟨z, hz1, hz2⟩
    rcases le_total (nn x W) (nn y W') with h | h
    · apply hz1.2
      apply subset_closure
      exact mem_biUnion (x := y) hyW (hVmono _ _ _ h (interior_subset hz2.1))
    · apply hz2.2
      apply subset_closure
      exact mem_biUnion (x := x) hxW' (hVmono _ _ _ h (interior_subset hz1.1))
  -- Zorn
  let 𝒮 : Set (Set (X × Set X)) := {Q | (∀ q ∈ Q, q.1 ≠ p ∧ IsOpen q.2 ∧ q.1 ∈ q.2 ∧
      q.2 ⊆ H q.1 {p}ᶜ) ∧ ∀ q ∈ Q, ∀ q' ∈ Q, q'.1 ∈ q.2 → q'.1 = q.1}
  obtain ⟨Q, hQ, hQmax⟩ := zorn_subset 𝒮 (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · rintro q ⟨A, hA, hqA⟩; exact (hc hA).1 q hqA
    · rintro q ⟨A, hA, hqA⟩ q' ⟨B, hB, hqB⟩
      rcases hch.total hA hB with h | h
      · exact (hc hB).2 q (h hqA) q' hqB
      · exact (hc hA).2 q hqA q' (h hqB))
  let D : Set X := Prod.fst '' Q
  have hpD : p ∉ D := by
    rintro ⟨q, hq, rfl⟩; exact (hQ.1 q hq).1 rfl
  have hDd : ∀ d ∈ D, ∃ N, IsOpen N ∧ N ∩ D = {d} := by
    rintro d ⟨q, hq, rfl⟩
    refine ⟨q.2, (hQ.1 q hq).2.1, ?_⟩
    ext y; constructor
    · rintro ⟨hy, q', hq', rfl⟩; exact hQ.2 q hq q' hq' hy
    · intro hy; rw [mem_singleton_iff] at hy; subst hy
      exact ⟨(hQ.1 q hq).2.2.1, q, hq, rfl⟩
  have hpcl := hunt D hpD hDd
  set W : Set X := (closure D)ᶜ with hWdef
  have hWo : IsOpen W := isClosed_closure.isOpen_compl
  have hpW : p ∈ W := hpcl
  obtain ⟨y, hyH, hyp⟩ : ∃ y ∈ H p W, y ≠ p := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    apply hp
    have : H p W = {p} := by
      ext z; constructor
      · intro hz; exact hcon z hz
      · intro hz; rw [mem_singleton_iff] at hz; subst hz; exact hHmem _ _ hWo hpW
    rw [← this]; exact hHo p W
  have hyW : y ∈ W := hHsub p W hyH
  have hpc : IsOpen ({p}ᶜ : Set X) := isOpen_compl_singleton
  let q0 : X × Set X := (y, H y {p}ᶜ ∩ W)
  have hnew : insert q0 Q ∈ 𝒮 := by
    refine ⟨?_, ?_⟩
    · rintro q (rfl | hq)
      · exact ⟨hyp, (hHo _ _).inter hWo, ⟨hHmem _ _ hpc hyp, hyW⟩, inter_subset_left⟩
      · exact hQ.1 q hq
    · rintro q (rfl | hq) q' (rfl | hq') hmem
      · rfl
      · exfalso
        exact hmem.2 (subset_closure ⟨q', hq', rfl⟩)
      · exfalso
        exact hMN q.1 {p}ᶜ p W (fun h => h (subset_closure ⟨q, hq, rfl⟩))
          (fun h => h rfl) ⟨y, (hQ.1 q hq).2.2.2 hmem, hyH⟩
      · exact hQ.2 q hq q' hq' hmem
  have := hQmax hnew (subset_insert _ _) (mem_insert q0 Q)
  exact hyW (subset_closure ⟨q0, this, rfl⟩)

end OMA.Aux87

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320200.main) := by
  intro h
  have hs := h OMA.Aux87.XX
    (OMA.Aux87.semi_of_inj OMA.Aux87.XX (fun z => @Encodable.encode (Option (ℕ × ℕ)) _ z)
      (fun a b hab => @Encodable.encode_injective (Option (ℕ × ℕ)) _ a b hab))
    OMA.Aux87.hered
  exact OMA.Aux87.not_strat OMA.Aux87.XX OMA.Aux87.pp OMA.Aux87.none_not_isolated
    (fun D hpD hD => OMA.Aux87.remote D hpD hD) hs
