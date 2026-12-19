import OMAStatements.S_erdos_866

open OMA.S_erdos_866
open Filter
open scoped BigOperators

namespace E866

def clique (A S : Finset ℕ) : Prop :=
  (∀ x ∈ S, 0 < x) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A

lemma threshold_min (k N : ℕ) : IsThreshold k N (g k N) := by
  apply Nat.sInf_mem (s := {m : ℕ | IsThreshold k N m})
  refine ⟨N + 1, fun A hA hcard => ?_⟩
  have hc := Finset.card_le_card hA
  rw [Nat.card_Icc] at hc
  omega

lemma threshold_le {k N m : ℕ} (h : IsThreshold k N m) : g k N ≤ m :=
  Nat.sInf_le h

lemma g_le {k N : ℕ} : g k N ≤ N + 1 := by
  apply threshold_le
  intro A hA hcard
  have hc := Finset.card_le_card hA
  rw [Nat.card_Icc] at hc
  omega

lemma clique.has {A S : Finset ℕ} (h : clique A S) {k : ℕ} (hk : k ≤ S.card) :
    HasPairwiseSums k A := by
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq hk
  let e : Fin k ≃ T := (Finset.equivFinOfCardEq hc).symm
  let b : Fin k → ℕ := fun i => (e i).val
  have hi : Function.Injective b := fun i j he => e.injective (Subtype.ext he)
  exact ⟨b, hi, fun i => h.1 _ (hT (e i).property),
    fun i j hij => h.2 _ (hT (e i).property) _ (hT (e j).property)
      (fun he => (ne_of_lt hij) (hi he))⟩

lemma has_clique {A : Finset ℕ} {k : ℕ} (h : HasPairwiseSums k A) :
    ∃ S : Finset ℕ, S.card = k ∧ clique A S := by
  classical
  obtain ⟨b, hi, hp, hb⟩ := h
  refine ⟨Finset.univ.image b, by simp [Finset.card_image_of_injective _ hi], ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hp i
  · intro x hx y hy hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    rcases lt_or_gt_of_ne (show i ≠ j from fun he => hne (congrArg b he)) with hh | hh
    · exact hb _ _ hh
    · simpa [add_comm] using hb _ _ hh

lemma clique.mono {A S T : Finset ℕ} (h : clique A T) (hs : S ⊆ T) : clique A S :=
  ⟨fun x hx => h.1 x (hs hx), fun x hx y hy => h.2 x (hs hx) y (hs hy)⟩

lemma clique.insert {A S : Finset ℕ} {x : ℕ} (h : clique A S) (hx : 0 < x)
    (hy : ∀ y ∈ S, x + y ∈ A) : clique A (insert x S) := by
  constructor
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · exact h.1 _ hz
  · intro a ha b hb hn
    rcases Finset.mem_insert.mp ha with hae | ha
    · subst a
      rcases Finset.mem_insert.mp hb with hbe | hb
      · exact (hn hbe.symm).elim
      · exact hy _ hb
    · rcases Finset.mem_insert.mp hb with hbe | hb
      · subst b
        simpa [add_comm] using hy _ ha
      · exact h.2 _ ha _ hb hn

def odds (N : ℕ) : Finset ℕ := (Finset.range N).image (fun j => 2 * j + 1)

lemma mem_odds {x N : ℕ} : x ∈ odds N ↔ x % 2 = 1 ∧ x ≤ 2 * N := by
  simp only [odds, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro hx
    exact ⟨x / 2, by omega, by omega⟩

@[simp] lemma card_odds (N : ℕ) : (odds N).card = N := by
  rw [odds, Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  dsimp at h
  omega

def evens (A : Finset ℕ) : Finset ℕ := A.filter (fun x => x % 2 = 0)

lemma evens_data {A : Finset ℕ} {N m : ℕ} (hA : A ⊆ Finset.Icc 1 (2 * N))
    (hm : N + m ≤ A.card) :
    m ≤ (evens A).card ∧ (odds N \ A).card ≤ (evens A).card := by
  have hsub : A.filter (fun x => x % 2 ≠ 0) = odds N ∩ A := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, mem_odds]
    constructor
    · rintro ⟨hx, hp⟩
      exact ⟨⟨by omega, (Finset.mem_Icc.mp (hA hx)).2⟩, hx⟩
    · rintro ⟨⟨hp, _⟩, hx⟩
      exact ⟨hx, by omega⟩
  have h := Finset.card_filter_add_card_filter_not (s := A) (fun x => x % 2 = 0)
  rw [hsub] at h
  have h' := Finset.card_sdiff_add_card_inter (odds N) A
  rw [card_odds] at h'
  unfold evens
  omega

lemma bad_evens {k N : ℕ} {E : Finset ℕ}
    (hE : ∀ x ∈ E, x % 2 = 0 ∧ 1 ≤ x ∧ x ≤ 2 * N)
    (hbad : ¬ HasPairwiseSums k (odds N ∪ E)) : E.card < g k N := by
  have hs : odds N ∪ E ⊆ Finset.Icc 1 (2 * N) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have := mem_odds.mp hx
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact Finset.mem_Icc.mpr (hE x hx).2
  have hd : Disjoint (odds N) E := Finset.disjoint_left.mpr (by
    intro x hx hy
    have := (mem_odds.mp hx).1
    have := (hE x hy).1
    omega)
  rw [← not_le]
  intro hg
  apply hbad
  apply threshold_min k N _ hs
  rw [Finset.card_union_of_disjoint hd, card_odds]
  omega

lemma parity_part {S : Finset ℕ} (r : ℕ) (hS : 2 * r ≤ S.card + 1) :
    ∃ T ⊆ S, r ≤ T.card ∧ ∃ p : ℕ, ∀ x ∈ T, x % 2 = p := by
  let U := evens S
  have hU : U ⊆ S := Finset.filter_subset _ _
  by_cases he : r ≤ U.card
  · exact ⟨U, hU, he, 0, fun x hx => (Finset.mem_filter.mp hx).2⟩
  · refine ⟨S \ U, Finset.sdiff_subset, ?_, 1, fun x hx => ?_⟩
    · rw [Finset.card_sdiff_of_subset hU]
      omega
    · obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
      have hh : x % 2 ≠ 0 := fun h => hn (Finset.mem_filter.mpr ⟨hm,h⟩)
      omega

lemma ordered_triple {S : Finset ℕ} (hS : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c := by
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq hS
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  let a := T.min' hne
  let U := T.erase a
  have ha : a ∈ T := Finset.min'_mem _ _
  have hu : U.card = 2 := by rw [Finset.card_erase_of_mem ha, hc]
  have une : U.Nonempty := Finset.card_pos.mp (by omega)
  let b := U.min' une
  have hb : b ∈ U := Finset.min'_mem _ _
  have hV : (U.erase b).card = 1 := by rw [Finset.card_erase_of_mem hb, hu]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (U.erase b).card by omega)
  have hc' := Finset.mem_erase.mp hc
  have hb' := Finset.mem_erase.mp hb
  have hc'' := Finset.mem_erase.mp hc'.2
  have hab : a ≤ b := Finset.min'_le _ _ hb'.2
  have hbc : b ≤ c := Finset.min'_le _ _ hc'.2
  exact ⟨a, hT ha, b, hT hb'.2, c, hT hc''.2, by omega, by omega⟩

end E866

namespace E866

def pairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2)

lemma mem_pairs {S : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ pairs S ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 := by
  simp [pairs, and_assoc]

lemma card_pairs (S : Finset ℕ) : 2 * (pairs S).card + S.card = S.card * S.card := by
  classical
  let G := (S ×ˢ S).filter (fun p => p.2 < p.1)
  let D := S.image (fun x => (x,x))
  have hg : G.card = (pairs S).card := by
    have hg' : G.image Prod.swap = pairs S := by
      ext p
      simp only [Finset.mem_image, mem_pairs, G, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨x,y⟩, ⟨⟨hx,hy⟩,hxy⟩, rfl⟩
        exact ⟨hy,hx,hxy⟩
      · intro hp
        exact ⟨p.swap, ⟨⟨hp.2.1,hp.1⟩,hp.2.2⟩, Prod.swap_swap p⟩
    rw [← hg', Finset.card_image_of_injective]
    exact fun a b h => by simpa using congrArg Prod.swap h
  have hd : D.card = S.card := by
    apply Finset.card_image_of_injective
    exact fun a b h => congrArg Prod.fst h
  have hu : pairs S ∪ G ∪ D = S ×ˢ S := by
    ext ⟨x,y⟩
    simp only [Finset.mem_union, mem_pairs, G, D, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ((⟨hx,hy,_⟩ | ⟨⟨hx,hy⟩,_⟩) | ⟨z,hz,rfl,rfl⟩)
      all_goals exact ⟨by assumption, by assumption⟩
    · rintro ⟨hx,hy⟩
      rcases lt_trichotomy x y with h | rfl | h
      · exact Or.inl (Or.inl ⟨hx,hy,h⟩)
      · exact Or.inr ⟨x,hx,rfl,rfl⟩
      · exact Or.inl (Or.inr ⟨⟨hx,hy⟩,h⟩)
  have hdis : Disjoint (pairs S) G := Finset.disjoint_left.mpr (by
    intro p hp hq
    have h₁ := (mem_pairs.mp hp).2.2
    have h₂ := (Finset.mem_filter.mp hq).2
    omega)
  have hdis' : Disjoint (pairs S ∪ G) D := Finset.disjoint_left.mpr (by
    intro p hp hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (lt_irrefl x) (mem_pairs.mp hp).2.2
    · exact (lt_irrefl x) (Finset.mem_filter.mp hp).2)
  have h := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hdis', Finset.card_union_of_disjoint hdis,
    hg, hd, Finset.card_product] at h
  omega

lemma difference {B F : Finset ℕ} {M : ℕ} (hB : B ⊆ Finset.Icc 1 M)
    (hsmall : F.card < B.card) :
    ∃ d ∈ Finset.Icc 1 M, d ∉ F ∧
      B.card * B.card ≤ 2 * M * (B.filter (fun x => x+d ∈ B)).card +
        (2 * F.card + 1) * B.card := by
  classical
  let R := Finset.Icc 1 M \ F
  have hr : R.Nonempty := by
    apply Finset.nonempty_of_ne_empty
    intro he
    have hs : Finset.Icc 1 M ⊆ F := by
      intro x hx
      by_contra hn
      have hh : x ∈ R := Finset.mem_sdiff.mpr ⟨hx,hn⟩
      simp [he] at hh
    have := Finset.card_le_card (hB.trans hs)
    omega
  let f (p : ℕ × ℕ) := p.2 - p.1
  let w (d : ℕ) := ((pairs B).filter (fun p => f p = d)).card
  obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image R w hr
  have hd' := Finset.mem_sdiff.mp hd
  refine ⟨d,hd'.1,hd'.2,?_⟩
  have maps : Set.MapsTo f (pairs B : Set (ℕ × ℕ)) (↑(R ∪ F) : Set ℕ) := by
    intro p hp
    have hh := mem_pairs.mp hp
    have hy := Finset.mem_Icc.mp (hB hh.2.1)
    have hI : f p ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
    by_cases h : f p ∈ F
    · exact Finset.mem_union.mpr (Or.inr h)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hI,h⟩))
  have hw (a : ℕ) : w a ≤ (B.filter (fun x => x + a ∈ B)).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      have hh := Finset.mem_filter.mp hp
      have ht := mem_pairs.mp hh.1
      have he : p.1 + a = p.2 := by dsimp [f] at hh; omega
      exact Finset.mem_filter.mpr ⟨ht.1, he ▸ ht.2.1⟩
    · intro p hp q hq he
      have h₁ := Finset.mem_filter.mp hp
      have h₂ := Finset.mem_filter.mp hq
      have h₃ := (mem_pairs.mp h₁.1).2.2
      have h₄ := (mem_pairs.mp h₂.1).2.2
      dsimp [f] at h₁ h₂
      exact Prod.ext he (by omega)
  have hR : R.card ≤ M := by
    have h := Finset.card_le_card (Finset.sdiff_subset (s := Finset.Icc 1 M) (t := F))
    rw [Nat.card_Icc] at h
    change (Finset.Icc 1 M \ F).card ≤ M
    omega
  have hcard := Finset.card_eq_sum_card_fiberwise maps
  change (pairs B).card = ∑ a ∈ R ∪ F, w a at hcard
  have hdis : Disjoint R F := Finset.disjoint_left.mpr
    (fun a ha hf => (Finset.mem_sdiff.mp ha).2 hf)
  rw [Finset.sum_union hdis] at hcard
  have h₁ : ∑ a ∈ R, w a ≤ M * (B.filter (fun x => x+d ∈ B)).card := by
    calc
      _ ≤ ∑ _ ∈ R, (B.filter (fun x => x+d ∈ B)).card :=
        Finset.sum_le_sum (fun a ha => (hmax _ ha).trans (hw d))
      _ = R.card * (B.filter (fun x => x+d ∈ B)).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hR
  have h₂ : ∑ a ∈ F, w a ≤ F.card * B.card := by
    calc
      _ ≤ ∑ _ ∈ F, B.card :=
        Finset.sum_le_sum (fun a _ => (hw a).trans (Finset.card_filter_le _ _))
      _ = _ := by simp
  have hp := card_pairs B
  simp only [Nat.add_mul, Nat.mul_assoc, one_mul]
  omega

noncomputable def exponent (r : ℕ) : ℝ := 1 - ((2 : ℝ)⁻¹) ^ r

lemma exponent_nonneg (r : ℕ) : 0 ≤ exponent r := by
  have h : ((2 : ℝ)⁻¹) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold exponent
  linarith

lemma exponent_succ (r : ℕ) : exponent (r + 1) + exponent (r + 1) = 1 + exponent r := by
  simp only [exponent, pow_succ]
  ring

set_option maxHeartbeats 1500000 in
lemma cube (L r M : ℕ) (B F : Finset ℕ) (hF : F.card + r ≤ L)
    (hM : 1 ≤ M) (hB : B ⊆ Finset.Icc 1 M)
    (hlarge : (8 * (L : ℝ) + 8) * (M : ℝ) ^ exponent r ≤ B.card) :
    ∃ x ∈ B, ∃ D : Finset ℕ, D.card = r ∧
      (∀ d ∈ D, 0 < d ∧ d ∉ F) ∧ ∀ T ⊆ D, x + ∑ d ∈ T, d ∈ B := by
  classical
  induction r generalizing B F with
  | zero =>
    have h : (8 * (L : ℝ) + 8) ≤ B.card := by simpa [exponent] using hlarge
    have hlarge' : (8 : ℝ) ≤ B.card := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have hb : 0 < B.card := by exact_mod_cast (show (0 : ℝ) < B.card by linarith)
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hb
    refine ⟨x,hx,∅,rfl,by simp,fun T hT => ?_⟩
    have : T = ∅ := Finset.subset_empty.mp hT
    simpa [this] using hx
  | succ r ih =>
    let C : ℝ := 8 * (L : ℝ) + 8
    have hC : 0 < C := by dsimp [C]; positivity
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hpow : (1 : ℝ) ≤ (M : ℝ) ^ exponent (r + 1) :=
      Real.one_le_rpow hM' (exponent_nonneg _)
    have hbc : C ≤ (B.card : ℝ) := (le_mul_of_one_le_right hC.le hpow).trans hlarge
    have hfR : (F.card : ℝ) ≤ L := by exact_mod_cast (show F.card ≤ L by omega)
    have hfb : F.card < B.card := by
      exact_mod_cast (show (F.card : ℝ) < B.card by dsimp [C] at hbc; linarith)
    obtain ⟨d,hd,hdF,hcount⟩ := difference hB hfb
    let B' := B.filter (fun x => x+d ∈ B)
    have hSR : (B.card : ℝ) * B.card ≤
        2 * (M : ℝ) * B'.card + (2 * (F.card : ℝ) + 1) * B.card := by
      exact_mod_cast hcount
    have hhalf : 2 * (2 * (F.card : ℝ) + 1) ≤ B.card := by dsimp [C] at hbc; linarith
    have hbb : 0 ≤ (B.card : ℝ) := by positivity
    have hsq : (B.card : ℝ) * B.card ≤ 4 * (M : ℝ) * B'.card := by
      nlinarith [mul_le_mul_of_nonneg_right hhalf hbb]
    have hcalc : (C * (M : ℝ) ^ exponent (r + 1)) *
        (C * (M : ℝ) ^ exponent (r + 1)) =
        C * C * ((M : ℝ) * (M : ℝ) ^ exponent r) := by
      rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity : 0 < (M : ℝ)), exponent_succ,
        Real.rpow_add (by positivity : 0 < (M : ℝ)), Real.rpow_one]
    have hmore : (C * (M : ℝ) ^ exponent (r + 1)) *
        (C * (M : ℝ) ^ exponent (r + 1)) ≤ (B.card : ℝ) * B.card :=
      mul_le_mul hlarge hlarge (by positivity) hbb
    rw [hcalc] at hmore
    have hnew : C * (M : ℝ) ^ exponent r ≤ B'.card := by
      have hMpos : 0 < (M : ℝ) := by positivity
      have hh : 4 * (C * (M : ℝ) ^ exponent r) * (M : ℝ) ≤
          C * C * ((M : ℝ) * (M : ℝ) ^ exponent r) := by
        have hfour : 4 ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) L]
        nlinarith [mul_le_mul_of_nonneg_right hfour
          (show 0 ≤ C * (M : ℝ) * (M : ℝ) ^ exponent r by positivity)]
      exact (le_of_mul_le_mul_right (show (C * (M : ℝ) ^ exponent r) * (4*(M : ℝ)) ≤
        (B'.card : ℝ) * (4*(M : ℝ)) by linarith) (by positivity))
    have hF' : (insert d F).card + r ≤ L := by
      rw [Finset.card_insert_of_notMem hdF]
      omega
    obtain ⟨x,hx,D,hD,havoid,hcube⟩ := ih B' (insert d F) hF'
      ((Finset.filter_subset _ _).trans hB) hnew
    have hdD : d ∉ D := fun h => (havoid d h).2 (Finset.mem_insert_self _ _)
    refine ⟨x,(Finset.mem_filter.mp hx).1,insert d D,by simp [hdD,hD],?_,?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨(Finset.mem_Icc.mp hd).1,hdF⟩
      · exact ⟨(havoid _ ha).1,fun hf => (havoid _ ha).2 (Finset.mem_insert_of_mem hf)⟩
    · intro T hT
      by_cases hdt : d ∈ T
      · have ht : T.erase d ⊆ D := by
          intro a ha
          obtain ⟨hn,ha⟩ := Finset.mem_erase.mp ha
          exact (Finset.mem_insert.mp (hT ha)).resolve_left hn
        have hh := (Finset.mem_filter.mp (hcube _ ht)).2
        rw [← Finset.insert_erase hdt, Finset.sum_insert (Finset.notMem_erase _ _)]
        simpa [add_left_comm, add_comm, add_assoc] using hh
      · have ht : T ⊆ D := by
          intro a ha
          exact (Finset.mem_insert.mp (hT ha)).resolve_left (fun h => hdt (h ▸ ha))
        exact (Finset.mem_filter.mp (hcube _ ht)).1

end E866

namespace E866

lemma even_clique (k M : ℕ) {A B : Finset ℕ}
    (hM : 1 ≤ M) (hB : B ⊆ Finset.Icc 1 M)
    (hE : ∀ x ∈ B, x % 2 = 0 ∧ x ∈ A)
    (hlarge : (8 * (k : ℝ) + 8) * (M : ℝ) ^ exponent k ≤ B.card) :
    HasPairwiseSums k A := by
  obtain ⟨x,hx,D,hD,hd,hcube⟩ := cube k k M B ∅ (by simp) hM hB hlarge
  have hx2 := (hE _ hx).1
  have hx1 := (Finset.mem_Icc.mp (hB hx)).1
  let S := D.image (fun d => x / 2 + d)
  have hc : S.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h), hD]
  apply clique.has (S := S) _ (by omega)
  constructor
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have := (hd _ hi).1
    omega
  · intro a ha b hb hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    have hij : i ≠ j := fun h => hn (congrArg (fun d => x / 2 + d) h)
    have hsub : ({i,j} : Finset ℕ) ⊆ D := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hh := (hE _ (hcube _ hsub)).2
    rw [Finset.sum_insert (by simpa using hij), Finset.sum_singleton] at hh
    convert hh using 1 <;> omega

lemma has_shift {A B : Finset ℕ} {k d : ℕ} (h : HasPairwiseSums k B)
    (hs : ∀ x ∈ B, x + 2*d ∈ A) : HasPairwiseSums k A := by
  obtain ⟨b,hinj,hpos,hpair⟩ := h
  refine ⟨fun i => b i + d, fun i j he => hinj (Nat.add_right_cancel he),
    fun i => by dsimp; have := hpos i; omega, fun i j hij => ?_⟩
  change b i + d + (b j + d) ∈ A
  convert hs _ (hpair i j hij) using 1 <;> omega

lemma eventually_rpow (a : ℝ) (ha : 0 < a) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) ^ a := by
  let u := max 1 c
  obtain ⟨K,hK⟩ := exists_nat_gt (u ^ (1/a))
  filter_upwards [eventually_ge_atTop K] with n hn
  have hn' : (K : ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0 ≤ u := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have he := Real.rpow_le_rpow (Real.rpow_nonneg hu _) (hK.le.trans hn') ha.le
  rw [← Real.rpow_mul hu, show 1/a*a = 1 by field_simp, Real.rpow_one] at he
  exact (le_max_right _ _).trans he

lemma eventually_small (k D : ℕ) (c : ℝ) (hc : 0 < c) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, (8 * (k : ℝ) + 8) * ((D : ℝ) * n) ^ exponent k ≤ c * n := by
  let a := ((2 : ℝ)⁻¹) ^ k
  have ha : 0 < a := by dsimp [a]; positivity
  filter_upwards [eventually_rpow a ha ((8 * (k : ℝ) + 8) * (D : ℝ) ^ exponent k / c),
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : (n : ℝ) ^ a * (n : ℝ) ^ exponent k = n := by
    rw [← Real.rpow_add hnpos, show a + exponent k = 1 by dsimp [a, exponent]; ring,
      Real.rpow_one]
  rw [Real.mul_rpow (by positivity) hnpos.le]
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hn)
    (Real.rpow_nonneg hnpos.le (exponent k))
  calc
    _ = ((8 * (k : ℝ) + 8) * (D : ℝ) ^ exponent k) *
        (n : ℝ) ^ exponent k := by ring
    _ ≤ _ := hh
    _ = c * ((n : ℝ) ^ a * (n : ℝ) ^ exponent k) := by ring
    _ = c * n := congrArg (fun z => c*z) hp
  
lemma card_bound_of_failure {N k : ℕ} {A : Finset ℕ} (hN : 1 ≤ N)
    (hA : A ⊆ Finset.Icc 1 (2 * N)) (hn : ¬ HasPairwiseSums k A) :
    ((evens A).card : ℝ) < (8 * (k : ℝ) + 8) * ((2 * N : ℕ) : ℝ) ^ exponent k := by
  apply lt_of_not_ge
  intro hc
  exact hn (even_clique k (2*N) (by omega) ((Finset.filter_subset _ _).trans hA)
    (fun x hx => let h := Finset.mem_filter.mp hx; ⟨h.2,h.1⟩) hc)

lemma upper_general (k : ℕ) :
    Asymptotics.IsBigO atTop (fun N : ℕ => (g k N : ℝ))
      (fun N : ℕ => (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ k)) := by
  let C := (8 * (k : ℝ) + 8) * (2 : ℝ) ^ exponent k
  refine Asymptotics.IsBigO.of_bound (C + 1) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow : 1 ≤ (N : ℝ) ^ exponent k := Real.one_le_rpow hN' (exponent_nonneg _)
  have he : exponent k = 1 - 1 / (2 : ℝ) ^ k := by rw [exponent, inv_pow, one_div]
  rw [← he, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  let m := ⌈C * (N : ℝ) ^ exponent k⌉₊
  have hg : g k N ≤ m := by
    apply threshold_le
    intro A hA hm
    by_contra hn
    have hf := card_bound_of_failure hN hA hn
    have ht : (m : ℝ) ≤ (evens A).card := by exact_mod_cast (evens_data hA hm).1
    have hm' : C * (N : ℝ) ^ exponent k ≤ m := Nat.le_ceil _
    push_cast at hf
    rw [Real.mul_rpow (by positivity) (by positivity)] at hf
    rw [← mul_assoc] at hf
    change ((evens A).card : ℝ) < C * (N : ℝ) ^ exponent k at hf
    linarith
  have hm' : (m : ℝ) ≤ C * (N : ℝ) ^ exponent k + 1 := by
    exact (Nat.ceil_lt_add_one (by dsimp [C]; positivity)).le
  have hc : (g k N : ℝ) ≤ m := by exact_mod_cast hg
  linarith

lemma interior (k : ℕ) : ∃ T : ℕ, 1 ≤ T ∧
    ∀ {N : ℕ} {A : Finset ℕ}, A ⊆ Finset.Icc 1 (2*N) →
    T ≤ (evens A).card → ¬ HasPairwiseSums k A →
    let t := (evens A).card
    let B := (evens A).filter (fun x => 100*t ≤ x ∧ x ≤ 2*(N-50*t))
    t ≤ 2*B.card := by
  have he := (eventually_small k 100 (1/4) (by norm_num) (by decide)).and
    (eventually_ge_atTop (1 : ℕ))
  obtain ⟨T, hT⟩ := eventually_atTop.1 he
  refine ⟨max T 1, by omega, ?_⟩
  intro N A hA hT' hn t B
  have htT : T ≤ t := (le_max_left _ _).trans hT'
  obtain ⟨hsmall',ht1⟩ := hT t htT
  have hsmall : (8 * (k : ℝ) + 8) * ((100*t : ℕ) : ℝ) ^ exponent k ≤ (1/4) * t := by
    exact_mod_cast hsmall'
  let E := evens A
  let L := E.filter (fun x => x < 100*t)
  let s := 2*(N-50*t)
  let U := E.filter (fun x => s < x)
  have hL : (L.card : ℝ) < (1/4 : ℝ) * t := by
    by_contra! h
    apply hn
    apply even_clique k (100*t) (B := L) (by omega) _ _ (hsmall.trans h)
    · intro x hx
      obtain ⟨hx,hl⟩ := Finset.mem_filter.mp hx
      have hh := (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hx).1)).1
      exact Finset.mem_Icc.mpr ⟨hh,by omega⟩
    · intro x hx
      have hh := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
      exact ⟨hh.2,hh.1⟩
  let U' := U.image (fun x => x-s)
  have hcard : U'.card = U.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' : s < x := (Finset.mem_filter.mp hx).2
    have hy' : s < y := (Finset.mem_filter.mp hy).2
    dsimp at hxy
    omega
  have hU : (U.card : ℝ) < (1/4 : ℝ) * t := by
    by_contra! h
    apply hn
    apply has_shift (d := N-50*t) (B := U')
    · have hh : (1/4 : ℝ) * t ≤ U'.card := by rwa [hcard]
      apply even_clique k (100*t) (A := U') (B := U') (by omega) _ _ (hsmall.trans hh)
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        have hy' := Finset.mem_filter.mp hy
        have hyy := (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hy'.1).1)).2
        exact Finset.mem_Icc.mpr ⟨by omega,by dsimp [s] at *; omega⟩
      · intro x hx
        refine ⟨?_,hx⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        have hy' := Finset.mem_filter.mp hy
        have hyy := (Finset.mem_filter.mp hy'.1).2
        dsimp [s] at *
        omega
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hyA := (Finset.mem_filter.mp hy'.1).1
      convert hyA using 1
      dsimp [s] at *
      omega
  have hsub : E ⊆ B ∪ L ∪ U := by
    intro x hx
    by_cases h₁ : x < 100*t
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨hx,h₁⟩))))
    by_cases h₂ : s < x
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx,h₂⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨hx,by omega,by simpa [s] using (not_lt.mp h₂)⟩))))
  have hle : t ≤ B.card + L.card + U.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hl : (t : ℝ) ≤ B.card + L.card + U.card := by exact_mod_cast hle
  exact_mod_cast (show (t : ℝ) ≤ 2 * B.card by linarith)

end E866

namespace E866

lemma sums_three {A : Finset ℕ} {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : a + b ∈ A) (h₂ : a + c ∈ A) (h₃ : b + c ∈ A) :
    HasPairwiseSums 3 A := by
  refine ⟨![a,b,c], ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro i
    fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | assumption | contradiction

lemma three_lower {N : ℕ} (hN : 1 ≤ N) : 2 ≤ g 3 N := by
  have h := bad_evens (k := 3) (N := N) (E := {2}) (by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst x
    omega) (by
    rintro ⟨b, hi, hp, hb⟩
    have odd_sum (i j : Fin 3) (hij : i < j) : (b i + b j) % 2 = 1 := by
      rcases Finset.mem_union.mp (hb i j hij) with he | he
      · exact (mem_odds.mp he).1
      · simp only [Finset.mem_singleton] at he
        have hn : b i ≠ b j := fun h => (ne_of_lt hij) (hi h)
        have := hp i
        have := hp j
        omega
    have h01 := odd_sum 0 1 (by decide)
    have h02 := odd_sum 0 2 (by decide)
    have h12 := odd_sum 1 2 (by decide)
    omega)
  have hh : 1 < g 3 N := by simpa using h
  omega

lemma three_upper {N : ℕ} (hN : 4 ≤ N) : g 3 N ≤ 2 := by
  classical
  apply threshold_le
  intro A hA hcard
  by_contra hnone
  have interval {x : ℕ} (hx : x ∈ A) := Finset.mem_Icc.mp (hA hx)
  let P := A.filter (fun x => x % 2 = 1 ∧ 3 ≤ x)
  have pnon : P.Nonempty := by
    by_contra hn
    have he (x : ℕ) (hx : x ∈ A) : x % 2 = 0 ∨ x = 1 := by
      have hh := interval hx
      by_contra h
      exact hn ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩⟩
    have hsub : A ⊆ insert 1 ((Finset.Icc 1 N).image (fun j => 2 * j)) := by
      intro x hx
      rcases he x hx with hh | rfl
      · have hb := interval hx
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x / 2, ?_, by omega⟩)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · exact Finset.mem_insert_self _ _
    have hl := Finset.card_le_card hsub
    have hu := Finset.card_insert_le 1 ((Finset.Icc 1 N).image (fun j => 2 * j))
    have hi := Finset.card_image_le (s := Finset.Icc 1 N) (f := fun j => 2 * j)
    rw [Nat.card_Icc] at hi
    omega
  let p := P.min' pnon
  have hp := Finset.mem_filter.mp (Finset.min'_mem P pnon)
  change p ∈ A ∧ p % 2 = 1 ∧ 3 ≤ p at hp
  have hp1 : p ≠ 1 := by have := hp.2.2; omega
  have adjacent {x : ℕ} (hx : p < x) (hxa : x ∈ A) (hxb : x + 1 ∈ A) : False := by
    let m := p / 2
    let j := x - m
    apply hnone
    apply sums_three (a := m) (b := m + 1) (c := j)
    all_goals dsimp [m, j] at *
    all_goals first | omega | convert hp.1 using 1 <;> omega | convert hxa using 1 <;> omega | convert hxb using 1 <;> omega
  let f (x : ℕ) := if x = 1 then N else if x = p then N + 1 else x / 2 - 1
  have regular {x : ℕ} (hx : x ∈ A) (h1 : x ≠ 1) (hp' : x ≠ p) :
      2 ≤ x ∧ (x % 2 = 1 → p < x) := by
    have h := interval hx
    refine ⟨by omega, fun hxodd => ?_⟩
    have hm : p ≤ x := Finset.min'_le P x (Finset.mem_filter.mpr ⟨hx, by omega⟩)
    omega
  have frange {x : ℕ} (hx : x ∈ A) (h1 : x ≠ 1) (hp' : x ≠ p) : f x < N := by
    have := interval hx
    simp [f, h1, hp']
    omega
  have hsub : A.image f ⊆ Finset.range (N + 2) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range]
    by_cases h1 : x = 1
    · simp [f, h1]
    by_cases h2 : x = p
    · simp [f, h2, hp1]
    · have := frange hx h1 h2
      omega
  have hf : Set.InjOn f (↑A : Set ℕ) := by
    intro x hx y hy he
    change x ∈ A at hx
    change y ∈ A at hy
    have hix := interval hx
    have hiy := interval hy
    have hp3 := hp.2.2
    change (if x = 1 then N else if x = p then N + 1 else x / 2 - 1) =
      (if y = 1 then N else if y = p then N + 1 else y / 2 - 1) at he
    split_ifs at he with hx1 hy1 hyp hxp <;> try omega
    have hrx := regular hx (show x ≠ 1 by assumption) (show x ≠ p by assumption)
    have hry := regular hy (show y ≠ 1 by assumption) (show y ≠ p by assumption)
    have ho := hp.2.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · have hyy : y % 2 = 1 := by omega
      have hpy := hry.2 hyy
      have hy' : y = x + 1 := by omega
      exact adjacent (by omega) hx (hy' ▸ hy)
    · have hxx : x % 2 = 1 := by omega
      have hpx := hrx.2 hxx
      have hx' : x = y + 1 := by omega
      exact adjacent (by omega) hy (hx' ▸ hx)
  have hall := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_range, Finset.card_image_of_injOn hf]
    exact hcard)
  have heven : ∀ t : ℕ, 1 ≤ t → t ≤ N → 2 * t ∈ A := by
    suffices h : ∀ d : ℕ, d < N → 2 * (N - d) ∈ A by
      intro t ht htN
      convert h (N - t) (by omega) using 1 <;> omega
    intro d
    induction d with
    | zero =>
        intro hd
        have hmem : N - 1 ∈ A.image f := by rw [hall]; exact Finset.mem_range.mpr (by omega)
        obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hmem
        have hix := interval hx
        by_cases hx1 : x = 1 <;> by_cases hxp : x = p <;>
          simp [f, hx1, hxp, hp1] at hfx <;>
          try omega
        have he : x = 2 * N := by omega
        simpa [he] using hx
    | succ d ih =>
        intro hd
        have hh := ih (by omega)
        let j := N - (d + 1)
        have hmem : j - 1 ∈ A.image f := by rw [hall]; exact Finset.mem_range.mpr (by dsimp [j]; omega)
        obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hmem
        have hix := interval hx
        by_cases hx1 : x = 1 <;> by_cases hxp : x = p <;>
          (simp [f, hx1, hxp, hp1] at hfx; try (dsimp [j] at hfx; omega))
        have hr := regular hx hx1 hxp
        have hcases : x = 2 * j ∨ x = 2 * j + 1 := by dsimp [j] at *; omega
        rcases hcases with he | he
        · simpa [he, j] using hx
        · exfalso
          have hpx := hr.2 (by omega)
          apply adjacent hpx hx
          convert hh using 1
          dsimp [j] at he
          omega
  exact hnone (sums_three (a := 1) (b := 3) (c := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (heven 2 (by omega) (by omega)) (heven 3 (by omega) (by omega)) (heven 4 (by omega) (by omega)))

lemma eventually_three : ∀ᶠ N : ℕ in atTop, g 3 N = 2 := by
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN
  exact le_antisymm (three_upper hN) (three_lower (by omega))

lemma five_lower {N L : ℕ} (hL : (2 : ℕ) ^ L ≤ N) : L + 1 < g 5 N := by
  classical
  let E := (Finset.range (L + 1)).image (fun j => (2 : ℕ) ^ (j + 1))
  have heven {x : ℕ} (hx : x ∈ E) : x % 2 = 0 ∧ 1 ≤ x ∧ x ≤ 2 * N := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hj' := Finset.mem_range.mp hj
    have hm : (2 : ℕ) ^ j ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < (2 : ℕ) ^ j := by positivity
    change 2 ^ (j + 1) % 2 = 0 ∧ 1 ≤ 2 ^ (j + 1) ∧ 2 ^ (j + 1) ≤ 2 * N
    rw [pow_succ]
    omega
  have hE : E.card = L + 1 := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    apply StrictMono.injective
    intro a b hab
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [← hE]
  apply bad_evens (fun _ hx => heven hx)
  intro h
  obtain ⟨S,hS,hcl⟩ := has_clique h
  obtain ⟨T,hT,hc,p,hp⟩ := parity_part 3 (by omega : 2*3 ≤ S.card+1)
  have hcl' := hcl.mono hT
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz⟩ := ordered_triple hc
  have hpow (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) (hh : a ≠ b) :
      ∃ j : ℕ, a+b = 2^j := by
    rcases Finset.mem_union.mp (hcl'.2 _ ha _ hb hh) with h | h
    · have ho := (mem_odds.mp h).1
      have h₁ := hp _ ha
      have h₂ := hp _ hb
      omega
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact ⟨j+1,hj.symm⟩
  obtain ⟨m,hm⟩ := hpow x z hx hz (by omega)
  obtain ⟨n,hn⟩ := hpow y z hy hz (by omega)
  have hmn : m < n := by
    by_contra! h
    have hh : (2 : ℕ)^n ≤ 2^m := Nat.pow_le_pow_right (by decide) h
    omega
  have hh : (2 : ℕ)^(m+1) ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ, ← hm, ← hn] at hh
  omega

lemma log_lower : Asymptotics.IsBigO atTop
    (fun N : ℕ => Real.log N) (fun N : ℕ => (g 5 N : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (Real.log 2) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hl : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hu : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) N
  have hg := five_lower hl
  have hnr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hur : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := by exact_mod_cast hu.le
  have hlog := Real.log_le_log (by linarith : 0 < (N : ℝ)) hur
  rw [Real.log_pow] at hlog
  rw [Real.norm_of_nonneg (Real.log_nonneg hnr), Real.norm_of_nonneg (by positivity)]
  have he : (↑(Nat.log 2 N + 1) : ℝ) ≤ (g 5 N : ℝ) := by exact_mod_cast hg.le
  nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

end E866

namespace E866

set_option maxHeartbeats 1500000 in
lemma augment {N t s : ℕ} {A S : Finset ℕ}
    (ht : 1 ≤ t) (hmiss : (odds N \ A).card ≤ t)
    (hs : s ∈ A) (he : s % 2 = 0) (hsl : 100*t ≤ s)
    (hcl : clique A S) (hc : S.card ≤ 4)
    (hp : ∃ p : ℕ, ∀ b ∈ S, b % 2 = p)
    (hnear : ∀ b ∈ S, b + s/2 + 20*t ≤ 2*N) :
    HasPairwiseSums (S.card+2) A := by
  classical
  obtain ⟨p,hp⟩ := hp
  let c := s/2
  let δ : ℕ := if c % 2 = p then 1 else 2
  let R := Finset.range (8*t+1)
  let v (i : ℕ) (j : Bool) := if j then c + (2*i+δ) else c - (2*i+δ)
  have hv (i : ℕ) (hi : i ∈ R) (j : Bool) :
      0 < v i j ∧ v i j % 2 ≠ p ∧ v i j ≤ c+18*t := by
    have hh := Finset.mem_range.mp hi
    have h₀ : 50*t ≤ c := by dsimp [c]; omega
    dsimp [v,δ]
    cases j <;> simp only [Bool.false_eq_true, if_false, if_pos rfl] <;>
      split_ifs <;> omega
  have hvsum (i : ℕ) (hi : i ∈ R) : v i false + v i true = s ∧ v i false ≠ v i true := by
    have hh := Finset.mem_range.mp hi
    have h₀ : 50*t ≤ c := by dsimp [c]; omega
    have h₁ : 2*c = s := by dsimp [c]; omega
    dsimp [v,δ]
    split_ifs <;> omega
  let P := S ×ˢ (Finset.univ : Finset Bool)
  let B (b : ℕ × Bool) := R.filter (fun i => b.1 + v i b.2 ∉ A)
  have hb (b : ℕ × Bool) (hb : b ∈ P) : (B b).card ≤ t := by
    have hb' := (Finset.mem_product.mp hb).1
    have hn := hnear _ hb'
    have hbp := hp _ hb'
    have hmaps : Set.MapsTo (fun i => b.1+v i b.2) (B b : Set ℕ) (↑(odds N \ A)) := by
      intro i hi
      have hh := Finset.mem_filter.mp hi
      obtain ⟨_, hpi,hvi⟩ := hv i hh.1 b.2
      have hh' : b.1 + v i b.2 ≤ 2*N := by dsimp [c] at hvi; omega
      have hpar : (b.1 + v i b.2) % 2 = 1 := by omega
      exact Finset.mem_sdiff.mpr ⟨mem_odds.mpr ⟨hpar,hh'⟩,hh.2⟩
    refine (Finset.card_le_card_of_injOn _ hmaps ?_).trans hmiss
    intro i hi j hj hij
    have hl := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hr := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have h₀ : 50*t ≤ c := by dsimp [c]; omega
    dsimp [v,δ] at hij
    cases b.2 <;> (try dsimp at hij) <;> split_ifs at hij <;> omega
  have hP : P.card ≤ 8 := by
    simp [P,Finset.card_product]
    omega
  have hB : (P.biUnion B).card ≤ 8*t := by
    calc
      _ ≤ ∑ b ∈ P, (B b).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ P, t := Finset.sum_le_sum hb
      _ = P.card*t := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hP
  obtain ⟨i,hi,hin⟩ : ∃ i ∈ R, i ∉ P.biUnion B := by
    by_contra! h
    have h' := Finset.card_le_card (show R ⊆ P.biUnion B from h)
    simp [R] at h'
    omega
  have cross (b : ℕ) (hb : b ∈ S) (j : Bool) : v i j + b ∈ A := by
    by_contra hn
    exact hin (Finset.mem_biUnion.mpr ⟨(b,j), Finset.mem_product.mpr ⟨hb,Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨hi,by simpa [add_comm] using hn⟩⟩)
  have hfalse : v i false ∉ S := fun h => (hv i hi false).2.1 (hp _ h)
  have htrue : v i true ∉ S := fun h => (hv i hi true).2.1 (hp _ h)
  have hcl' := hcl.insert (hv i hi false).1 (fun b hb => cross b hb false)
  have hcl'' := hcl'.insert (hv i hi true).1 (by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simpa [add_comm, (hvsum i hi).1] using hs
    · exact cross b hb true)
  apply hcl''.has
  have hnot : v i true ∉ insert (v i false) S := by
    intro hh
    rcases Finset.mem_insert.mp hh with heq | hm
    · exact (hvsum i hi).2 heq.symm
    · exact htrue hm
  rw [Finset.card_insert_of_notMem hnot, Finset.card_insert_of_notMem hfalse]

def middle (A : Finset ℕ) (N t : ℕ) : Finset ℕ :=
  (evens A).filter (fun x => 100*t ≤ x ∧ x ≤ 2*(N-50*t))

lemma middle_data {A : Finset ℕ} {N t x : ℕ} (hx : x ∈ middle A N t) :
    x ∈ A ∧ x % 2 = 0 ∧ 100*t ≤ x ∧ x+100*t ≤ 2*N := by
  have h := Finset.mem_filter.mp hx
  have hh := Finset.mem_filter.mp h.1
  exact ⟨hh.1,hh.2,h.2.1,by omega⟩

lemma middle_four {A : Finset ℕ} {N t s : ℕ}
    (ht : 1 ≤ t) (hm : (odds N \ A).card ≤ t) (hs : s ∈ middle A N t) :
    HasPairwiseSums 4 A := by
  obtain ⟨hA,he,hl,hr⟩ := middle_data hs
  let u := s/2-1
  let v := s/2+1
  have huv : u < v := by dsimp [u,v]; omega
  have hsum : u+v = s := by dsimp [u,v]; omega
  have h₁ : clique A ({v} : Finset ℕ) := by
    simp [clique,v]
  have h₂ : clique A ({u,v} : Finset ℕ) := h₁.insert (by dsimp [u]; omega) (by
    intro x hx
    have hh := Finset.mem_singleton.mp hx
    simpa [hh,hsum] using hA)
  have hcard : ({u,v} : Finset ℕ).card = 2 := by simp [ne_of_lt huv]
  simpa only [hcard] using augment ht hm hA he hl h₂ (by omega)
    ⟨v%2,by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> dsimp [u,v] <;> omega⟩
    (by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> dsimp [u,v] <;> omega)

lemma upper_four : ∃ C : ℕ, ∀ N : ℕ, g 4 N ≤ C := by
  obtain ⟨T,ht,hT⟩ := interior 4
  refine ⟨T,fun N => threshold_le ?_⟩
  intro A hA hcard
  by_contra! h
  obtain ⟨hc,hm⟩ := evens_data hA hcard
  have hh := hT hA hc h
  change (evens A).card ≤ 2*(middle A N (evens A).card).card at hh
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < (middle A N (evens A).card).card by omega)
  exact h (middle_four (by omega) hm hs)

lemma middle_five {A : Finset ℕ} {N t x y z : ℕ}
    (ht : 1 ≤ t) (hm : (odds N \ A).card ≤ t)
    (hx : x ∈ middle A N t) (hy : y ∈ middle A N t) (hz : z ∈ middle A N t)
    (hxy : x < y) (hyz : y < z) (hzx : z < 2*x) : HasPairwiseSums 5 A := by
  obtain ⟨hxA,hxe,hxl,hxr⟩ := middle_data hx
  obtain ⟨hyA,hye,hyl,hyr⟩ := middle_data hy
  obtain ⟨hzA,hze,hzl,hzr⟩ := middle_data hz
  let u := (x+y-z)/2
  let v := x-u
  let w := y-u
  have hu : 0 < u := by dsimp [u]; omega
  have huv : u < v := by dsimp [u,v]; omega
  have hvw : v < w := by dsimp [u,v,w]; omega
  have h₁ : u+v=x := by dsimp [u,v]; omega
  have h₂ : u+w=y := by dsimp [u,w]; omega
  have h₃ : v+w=z := by dsimp [u,v,w]; omega
  have cl₁ : clique A ({w} : Finset ℕ) := by simp [clique,show 0 < w by omega]
  have cl₂ : clique A ({v,w} : Finset ℕ) := cl₁.insert (by omega) (by
    intro a ha
    rw [Finset.mem_singleton.mp ha,h₃]
    exact hzA)
  have cl₃ : clique A ({u,v,w} : Finset ℕ) := cl₂.insert hu (by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · rwa [h₁]
    · rwa [h₂])
  have hc : ({u,v,w} : Finset ℕ).card = 3 := by
    simp [ne_of_lt huv, ne_of_lt hvw, ne_of_lt (huv.trans hvw)]
  simpa only [hc] using augment ht hm hxA hxe hxl cl₃ (by omega)
    ⟨u%2,by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> omega⟩
    (by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> omega)

set_option maxHeartbeats 1500000 in
lemma middle_six {A : Finset ℕ} {N t a b c d e f : ℕ}
    (ht : 1 ≤ t) (hm : (odds N \ A).card ≤ t)
    (ha : a ∈ middle A N t) (hb : b ∈ middle A N t) (hc : c ∈ middle A N t)
    (hd : d ∈ middle A N t) (he : e ∈ middle A N t) (hf : f ∈ middle A N t)
    (hac : a < c) (hce : c < e) (hef : e < f)
    (hs₁ : a+b = c+d) (hs₂ : c+d = e+f) (hfa : f < 2*a) :
    HasPairwiseSums 6 A := by
  obtain ⟨haA,hae,hal,har⟩ := middle_data ha
  obtain ⟨hbA,hbe,hbl,hbr⟩ := middle_data hb
  obtain ⟨hcA,hce',hcl,hcr⟩ := middle_data hc
  obtain ⟨hdA,hde,hdl,hdr⟩ := middle_data hd
  obtain ⟨heA,hee,hel,her⟩ := middle_data he
  obtain ⟨hfA,hfe,hfl,hfr⟩ := middle_data hf
  let u := (a+c-f)/2
  let v := a-u
  let w := c-u
  let z := e-u
  have hu : 0 < u := by dsimp [u]; omega
  have huv : u < v := by dsimp [u,v]; omega
  have hvw : v < w := by dsimp [u,v,w]; omega
  have hwz : w < z := by dsimp [u,w,z]; omega
  have h₁ : u+v=a := by dsimp [u,v]; omega
  have h₂ : u+w=c := by dsimp [u,w]; omega
  have h₃ : u+z=e := by dsimp [u,z]; omega
  have h₄ : v+w=f := by dsimp [u,v,w]; omega
  have h₅ : v+z=d := by dsimp [u,v,z]; omega
  have h₆ : w+z=b := by dsimp [u,w,z]; omega
  have cl₁ : clique A ({z} : Finset ℕ) := by simp [clique,show 0 < z by omega]
  have cl₂ : clique A ({w,z} : Finset ℕ) := cl₁.insert (by omega) (by
    intro j hj
    rw [Finset.mem_singleton.mp hj,h₆]
    exact hbA)
  have cl₃ : clique A ({v,w,z} : Finset ℕ) := cl₂.insert (by omega) (by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rwa [h₄]
    · rwa [h₅])
  have cl₄ : clique A ({u,v,w,z} : Finset ℕ) := cl₃.insert hu (by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · rwa [h₁]
    · rwa [h₂]
    · rwa [h₃])
  have hc' : ({u,v,w,z} : Finset ℕ).card = 4 := by
    simp [ne_of_lt huv, ne_of_lt hvw, ne_of_lt hwz, ne_of_lt (huv.trans hvw),
      ne_of_lt (hvw.trans hwz),ne_of_lt (huv.trans (hvw.trans hwz))]
  simpa only [hc'] using augment ht hm haA hae hal cl₄ (by omega)
    ⟨u%2,by
      intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> omega⟩
    (by
      intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> omega)

end E866

namespace E866

def block (S : Finset ℕ) (a : ℕ) := S.filter (fun x => a ≤ x ∧ x < 2*a)

lemma block_partition (S : Finset ℕ) (i : ℕ) :
    (S.filter (fun x => 1 ≤ x ∧ x < 4^(i+1))).card ≤
    (S.filter (fun x => 1 ≤ x ∧ x < 4^i)).card +
      (block S (4^i)).card + (block S (2*4^i)).card := by
  let L := S.filter (fun x => 1 ≤ x ∧ x < 4^i)
  let a := (4 : ℕ)^i
  have hsub : S.filter (fun x => 1 ≤ x ∧ x < 4^(i+1)) ⊆
      L ∪ block S a ∪ block S (2*a) := by
    intro x hx
    obtain ⟨hx,hp,hh⟩ := Finset.mem_filter.mp hx
    rw [pow_succ] at hh
    change x < a*4 at hh
    by_cases h : x < a
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨hx,hp,h⟩))))
    by_cases h' : x < 2*a
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨hx,by omega,h'⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx,by omega,by omega⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

lemma count_blocks (S : Finset ℕ) (H : ℕ → ℕ) (h0 : 0 ≤ H 0)
    (hh : ∀ i, H i + (block S (4^i)).card + (block S (2*4^i)).card ≤ H (i+1))
    (L : ℕ) : (S.filter (fun x => 1 ≤ x ∧ x < 4^L)).card ≤ H L := by
  induction L with
  | zero =>
    have he : S.filter (fun x => 1 ≤ x ∧ x < 4^0) = ∅ := by
      ext x
      simp only [Finset.mem_filter,Finset.notMem_empty,pow_zero,iff_false]
      omega
    rw [he,Finset.card_empty]
    exact h0
  | succ i ih =>
    have h := block_partition S i
    have := hh i
    omega

lemma block_five {A : Finset ℕ} {N t a : ℕ} (ht : 1 ≤ t)
    (hm : (odds N \ A).card ≤ t) (hn : ¬ HasPairwiseSums 5 A) :
    (block (middle A N t) a).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz⟩ := ordered_triple (show 3 ≤ _ by omega : 3 ≤
    (block (middle A N t) a).card)
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  have hz' := Finset.mem_filter.mp hz
  exact hn (middle_five ht hm hx'.1 hy'.1 hz'.1 hxy hyz (by omega))

lemma three_pairs {S : Finset ℕ} {w : ℕ}
    (h : 3 ≤ ((pairs S).filter (fun p => p.1 + p.2 = w)).card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, ∃ e ∈ S, ∃ f ∈ S,
      a < c ∧ c < e ∧ e < f ∧ a+b = c+d ∧ c+d = e+f := by
  let P := (pairs S).filter (fun p => p.1 + p.2 = w)
  let R := P.image Prod.fst
  have hr : R.card = P.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact Prod.ext he (by omega)
  obtain ⟨a,ha,c,hc,e,he,hac,hce⟩ := ordered_triple (show 3 ≤ R.card by rwa [hr])
  obtain ⟨⟨a',b⟩,ha',hae⟩ := Finset.mem_image.mp ha
  obtain ⟨⟨c',d⟩,hc',hce'⟩ := Finset.mem_image.mp hc
  obtain ⟨⟨e',f⟩,he',hee⟩ := Finset.mem_image.mp he
  dsimp at hae hce' hee
  subst a' c' e'
  obtain ⟨ha',has⟩ := Finset.mem_filter.mp ha'
  obtain ⟨hc',hcs⟩ := Finset.mem_filter.mp hc'
  obtain ⟨he',hes⟩ := Finset.mem_filter.mp he'
  obtain ⟨ha,hb,_⟩ := mem_pairs.mp ha'
  obtain ⟨hc,hd,_⟩ := mem_pairs.mp hc'
  obtain ⟨he,hf,hef⟩ := mem_pairs.mp he'
  exact ⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,hac,hce,hef,by omega,by omega⟩

lemma block_six {A : Finset ℕ} {N t a q : ℕ} (ht : 1 ≤ t)
    (hm : (odds N \ A).card ≤ t) (hn : ¬ HasPairwiseSums 6 A)
    (hq : 1 ≤ q) (haq : a ≤ 2*q*q) :
    (block (middle A N t) a).card ≤ 8*q := by
  let S := block (middle A N t) a
  let f (p : ℕ × ℕ) := p.1 + p.2
  have hf (p : ℕ × ℕ) (hp : p ∈ pairs S) : f p ∈ Finset.range (4*a+1) := by
    have h' := mem_pairs.mp hp
    have h₁ := (Finset.mem_filter.mp h'.1).2.2
    have h₂ := (Finset.mem_filter.mp h'.2.1).2.2
    exact Finset.mem_range.mpr (by dsimp [f]; omega)
  have hbound (w : ℕ) (_ : w ∈ Finset.range (4*a+1)) :
      ((pairs S).filter (fun p => f p = w)).card ≤ 2 := by
    by_contra! h
    obtain ⟨a',ha,b,hb,c,hc,d,hd,e,he,f',hf',h₁,h₂,h₃,h₄,h₅⟩ :=
      three_pairs (show 3 ≤ ((pairs S).filter (fun p => p.1 + p.2 = w)).card from h)
    have h₆ := Finset.mem_filter.mp ha
    have h₇ := Finset.mem_filter.mp hf'
    exact hn (middle_six ht hm h₆.1 (Finset.mem_filter.mp hb).1
      (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp he).1
      h₇.1 h₁ h₂ h₃ h₄ h₅ (by omega))
  have hcard := Finset.card_le_mul_card_image_of_maps_to hf 2 hbound
  rw [Finset.card_range] at hcard
  have hh := card_pairs S
  change S.card ≤ 8*q
  by_contra! hn'
  have h₁ : 8*q+1 ≤ S.card := by omega
  have h₂ := Nat.mul_le_mul h₁ (show 8*q ≤ S.card-1 by omega)
  have h₃ : S.card*(S.card-1) + S.card = S.card*S.card := by
    rw [← Nat.mul_succ, show (S.card-1).succ = S.card by omega]
  nlinarith

lemma upper_five : Asymptotics.IsBigO atTop
    (fun N : ℕ => (g 5 N : ℝ)) (fun N : ℕ => Real.log N) := by
  obtain ⟨T,ht,hT⟩ := interior 5
  refine Asymptotics.IsBigO.of_bound ((T+30) / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  let L := Nat.log 4 (2*N)+1
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < (4 : ℕ)) (2*N)
  have hg : g 5 N ≤ max T (8*L+1) := by
    apply threshold_le
    intro A hA hc
    by_contra! hn
    obtain ⟨he,hm⟩ := evens_data hA hc
    let t := (evens A).card
    have ht' : T ≤ t := (le_max_left _ _).trans he
    have hlarge : 8*L+1 ≤ t := (le_max_right _ _).trans he
    have hh := hT hA ht' hn
    let S := middle A N t
    change t ≤ 2*S.card at hh
    have hb (i : ℕ) (a : ℕ) : (block S a).card ≤ 2 :=
      block_five (by omega) hm hn
    have hfull : S.filter (fun x => 1 ≤ x ∧ x < 4^L) = S := by
      apply Finset.filter_true_of_mem
      intro x hx
      have hx' := Finset.mem_Icc.mp (hA (middle_data hx).1)
      exact ⟨hx'.1,hx'.2.trans_lt hp⟩
    have hcard := count_blocks S (fun i => 4*i) (by omega)
      (by intro i; have := hb i (4^i); have := hb i (2*4^i); omega) L
    rw [hfull] at hcard
    omega
  have hl := Nat.pow_log_le_self 4 (show 2*N ≠ 0 by omega)
  have hl' : (4 : ℝ)^Nat.log 4 (2*N) ≤ (2 : ℝ)*N := by exact_mod_cast hl
  have hnpos : 0 < (N : ℝ) := by linarith
  have hl'' := Real.log_le_log (by positivity) hl'
  rw [Real.log_pow, Real.log_mul (by norm_num) hnpos.ne', show (4 : ℝ) = 2^2 by norm_num,
    Real.log_pow] at hl''
  norm_num at hl''
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN'
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith : 0 ≤ Real.log N),
    div_mul_eq_mul_div]
  apply (le_div_iff₀ hlog2).2
  have hg' : (g 5 N : ℝ) ≤ T + 8*(L : ℝ)+1 := by
    exact_mod_cast (show g 5 N ≤ T+8*L+1 by omega)
  have hh := mul_le_mul_of_nonneg_right hg' hlog2.le
  have ht'' := mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg (α := ℝ) T)
  have hLn : (L : ℝ) = (Nat.log 4 (2*N) : ℝ) + 1 := by simp [L]
  rw [hLn] at hh
  nlinarith

lemma upper_six : Asymptotics.IsBigO atTop
    (fun N : ℕ => (g 6 N : ℝ)) (fun N : ℕ => Real.sqrt N) := by
  obtain ⟨T,ht,hT⟩ := interior 6
  refine Asymptotics.IsBigO.of_bound ((T : ℝ) + 130) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  let L := Nat.log 4 (2*N)
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < (4 : ℕ)) (2*N)
  have hg : g 6 N ≤ max T (64*2^L+1) := by
    apply threshold_le
    intro A hA hc
    by_contra! hn
    obtain ⟨he,hm⟩ := evens_data hA hc
    let t := (evens A).card
    have ht' : T ≤ t := (le_max_left _ _).trans he
    have hlarge : 64*2^L+1 ≤ t := (le_max_right _ _).trans he
    have hh := hT hA ht' hn
    let S := middle A N t
    change t ≤ 2*S.card at hh
    have hfull : S.filter (fun x => 1 ≤ x ∧ x < 4^(L+1)) = S := by
      apply Finset.filter_true_of_mem
      intro x hx
      have hx' := Finset.mem_Icc.mp (hA (middle_data hx).1)
      exact ⟨hx'.1,hx'.2.trans_lt hp⟩
    have hcard := count_blocks S (fun i => 16*2^i) (by omega) (by
      intro i
      have hq : 1 ≤ (2 : ℕ)^i := by exact Nat.pow_pos (by decide)
      have hq' : (4 : ℕ)^i = 2^i*2^i := by rw [← mul_pow]; norm_num
      have hb₁ := block_six (a := 4^i) (by omega : 1 ≤ t) hm hn hq
        (by rw [hq',mul_assoc]; omega)
      have hb₂ := block_six (a := 2*4^i) (by omega : 1 ≤ t) hm hn hq
        (by rw [hq',mul_assoc])
      change (block S (4^i)).card ≤ 8*2^i at hb₁
      change (block S (2*4^i)).card ≤ 8*2^i at hb₂
      rw [pow_succ]
      omega) (L+1)
    rw [hfull,pow_succ] at hcard
    omega
  have hpL : (4 : ℕ)^L ≤ 2*N := Nat.pow_log_le_self 4 (by omega)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : (1 : ℝ) ≤ Real.sqrt N := by
    simpa using (Real.sqrt_le_sqrt hN')
  have hpow : (2 : ℝ)^L ≤ 2 * Real.sqrt N := by
    have hh : (4 : ℝ)^L ≤ 2*(N : ℝ) := by exact_mod_cast hpL
    rw [show (4 : ℝ) = 2*2 by norm_num, mul_pow] at hh
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity),
      sq_nonneg ((2 : ℝ)^L - 2*Real.sqrt N)]
  have hg' : (g 6 N : ℝ) ≤ T + 64*(2 : ℝ)^L+1 := by
    exact_mod_cast (show g 6 N ≤ T + 64*2^L+1 by omega)
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) T)]

end E866

namespace E866

def sid (p a : ℕ) := 2*p*a + a^2 % p

lemma sid_inj {p a b : ℕ} (hp : 0 < p) (h : sid p a = sid p b) : a = b := by
  have ha := Nat.mod_lt (a^2) hp
  have hb := Nat.mod_lt (b^2) hp
  have he : a^2 % p + (2*p)*a = b^2 % p + (2*p)*b := by simpa [sid,add_comm] using h
  have hm := congrArg (fun x : ℕ => x%(2*p)) he
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : a^2%p < 2*p), Nat.mod_eq_of_lt (by omega : b^2%p < 2*p)] at hm
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*p) (by omega)

lemma sid_sum {p a b c d : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ha : a < p) (hb : b < p) (hc : c < p) (hd : d < p)
    (h : sid p a + sid p b = sid p c + sid p d) : a = c ∨ a = d := by
  have hraw : (a^2%p + b^2%p) + (2*p)*(a+b) = (c^2%p + d^2%p) + (2*p)*(c+d) := by
    dsimp [sid] at h
    linarith only [h]
  have hmod := congrArg (fun x : ℕ => x%(2*p)) hraw
  have hlt (x : ℕ) := Nat.mod_lt (x^2) hp.pos
  have hM₁ : a^2%p + b^2%p < 2*p := by have := hlt a; have := hlt b; omega
  have hM₂ : c^2%p + d^2%p < 2*p := by have := hlt c; have := hlt d; omega
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hM₁, Nat.mod_eq_of_lt hM₂] at hmod
  have hsum : a+b = c+d := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*p) (by omega)
  letI : Fact p.Prime := ⟨hp⟩
  have hcast (i : ℕ) : ((i^2%p : ℕ) : ZMod p) = (i : ZMod p)^2 := by
    rw [← Nat.cast_pow]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    exact Nat.mod_mod _ _
  have hs : (a : ZMod p)+b = c+d := by
    simpa only [Nat.cast_add] using congrArg (fun x : ℕ => (x : ZMod p)) hsum
  have hm := congrArg (fun x : ℕ => (x : ZMod p)) hmod
  push_cast at hm
  simp only [hcast] at hm
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_natCast_iff 2 0 p).1 (by simpa using hz)
    change 2%p = 0%p at hh
    simp [Nat.mod_eq_of_lt hp2] at hh
  have hfac : 2*((a : ZMod p)-c)*((a : ZMod p)-d) = 0 := by
    linear_combination hm - ((b : ZMod p)+c+d-a)*hs
  have h' : (a : ZMod p) = c ∨ (a : ZMod p) = d := by
    rcases mul_eq_zero.mp hfac with h₁ | h₂
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left htwo))
    · exact Or.inr (sub_eq_zero.mp h₂)
  rcases h' with h' | h'
  · have hh := (ZMod.natCast_eq_natCast_iff a c p).1 h'
    exact Or.inl (by simpa [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] using hh)
  · have hh := (ZMod.natCast_eq_natCast_iff a d p).1 h'
    exact Or.inr (by simpa [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hd] using hh)

lemma six_lower {N p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hN : 4*p*p ≤ N) : p < g 6 N := by
  classical
  let E := (Finset.range p).image (fun i => 4*sid p i+2)
  have hc : E.card = p := by
    rw [Finset.card_image_of_injective,Finset.card_range]
    intro a b h
    dsimp at h
    exact sid_inj hp.pos (by omega)
  have he {x : ℕ} (hx : x ∈ E) : x % 4 = 2 ∧ 1 ≤ x ∧ x ≤ 2*N := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hlt := Finset.mem_range.mp hi
    have hmod := Nat.mod_lt (i^2) hp.pos
    have hprod := Nat.mul_le_mul_left (2*p) (show i+1 ≤ p by omega)
    dsimp [sid]
    constructor
    · omega
    · constructor
      · omega
      · nlinarith
  rw [← hc]
  apply bad_evens (fun x hx => let h := he hx; ⟨by omega,h.2⟩)
  intro h
  obtain ⟨S,hS,hcl⟩ := has_clique h
  have same {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
      (hp : a%2 = b%2) : a+b ∈ E := by
    rcases Finset.mem_union.mp (hcl.2 _ ha _ hb hab) with h | h
    · have h' := (mem_odds.mp h).1
      omega
    · exact h
  let U := evens S
  have hu : U.card ≤ 2 := by
    by_contra! h
    obtain ⟨a,ha,b,hb,c,hc,h₁,h₂⟩ := ordered_triple (show 3 ≤ U.card from h)
    obtain ⟨ha,hap⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hbp⟩ := Finset.mem_filter.mp hb
    obtain ⟨hc,hcp⟩ := Finset.mem_filter.mp hc
    have h₃ := (he (same ha hb (by omega) (by omega))).1
    have h₄ := (he (same ha hc (by omega) (by omega))).1
    have h₅ := (he (same hb hc (by omega) (by omega))).1
    omega
  have hUS : U ⊆ S := Finset.filter_subset _ _
  obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq
    (show 4 ≤ (S \ U).card by rw [Finset.card_sdiff_of_subset hUS]; omega)
  let e : Fin 4 ≃ T := (Finset.equivFinOfCardEq hTc).symm
  let f (i : Fin 4) := (e i).val
  have fi : Function.Injective f := fun i j h => e.injective (Subtype.ext h)
  have hf (i : Fin 4) := Finset.mem_sdiff.mp (hT (e i).property)
  have hpar (i : Fin 4) : f i % 2 = 1 := by
    have hh : f i % 2 ≠ 0 := fun h => (hf i).2 (Finset.mem_filter.mpr ⟨(hf i).1,h⟩)
    omega
  have hpair (i j : Fin 4) (hij : i ≠ j) :
      ∃ a : ℕ, a < p ∧ f i + f j = 4*sid p a+2 := by
    have hs := same (hf i).1 (hf j).1 (fun h => hij (fi h)) ((hpar i).trans (hpar j).symm)
    obtain ⟨a,ha,h⟩ := Finset.mem_image.mp hs
    exact ⟨a,Finset.mem_range.mp ha,h.symm⟩
  obtain ⟨a,ha,h₁⟩ := hpair 0 1 (by decide)
  obtain ⟨b,hb,h₂⟩ := hpair 2 3 (by decide)
  obtain ⟨c,hc,h₃⟩ := hpair 0 2 (by decide)
  obtain ⟨d,hd,h₄⟩ := hpair 1 3 (by decide)
  rcases sid_sum hp hp2 ha hb hc hd (by omega) with heq | heq
  · subst c
    exact (by decide : (1 : Fin 4) ≠ 2) (fi (by omega))
  · subst d
    exact (by decide : (0 : Fin 4) ≠ 3) (fi (by omega))

lemma sqrt_lower : Asymptotics.IsBigO atTop
    (fun N : ℕ => Real.sqrt N) (fun N : ℕ => (g 6 N : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 16 ?_
  filter_upwards [eventually_ge_atTop (256 : ℕ)] with N hN
  let q := ⌊Real.sqrt N / 8⌋₊
  have h0 := Real.sqrt_nonneg (N : ℝ)
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have h16 : 16 ≤ Real.sqrt N := by
    have hh : (256 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hq₁ : (q : ℝ) ≤ Real.sqrt N / 8 := Nat.floor_le (by positivity)
  have hq₂ := Nat.lt_floor_add_one (Real.sqrt N / 8)
  change Real.sqrt N / 8 < (q : ℝ)+1 at hq₂
  have hq : 2 ≤ q := Nat.le_floor (by linarith)
  obtain ⟨p,hp,hqp,hpq⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
  have hpq' : (p : ℝ) ≤ 2*q := by exact_mod_cast hpq
  have hqp' : (q : ℝ) ≤ p := by exact_mod_cast hqp.le
  have hpR : (p : ℝ) ≤ Real.sqrt N / 2 := by linarith
  have hpn : 4*p*p ≤ N := by
    exact_mod_cast (show (4 : ℝ)*p*p ≤ N by
      nlinarith [mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) p) hpR])
  have hg := six_lower hp (by omega) hpn
  have hg' : (p : ℝ) ≤ g 6 N := by exact_mod_cast hg.le
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity)]
  linarith

end E866

namespace E866

def code (b : ℕ) : (d : ℕ) → (Fin d → ℕ) → ℕ
  | 0, _ => 0
  | d+1, v => v 0 + b * code b d (fun i => v i.succ)

lemma code_add (b d : ℕ) (u v : Fin d → ℕ) :
    code b d (fun i => u i+v i) = code b d u + code b d v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [code, ih, Nat.mul_add]
    omega

lemma code_inj {b d : ℕ} (hb : 0 < b) {u v : Fin d → ℕ}
    (hu : ∀ i, u i < b) (hv : ∀ i, v i < b) (he : code b d u = code b d v) : u = v := by
  induction d with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ d ih =>
    simp only [code] at he
    have hh := congrArg (fun x => x%b) he
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hu 0),Nat.mod_eq_of_lt (hv 0)] at hh
    have he' : code b d (fun i => u i.succ) = code b d (fun i => v i.succ) :=
      Nat.eq_of_mul_eq_mul_left hb (by omega)
    have h := ih (fun i => hu i.succ) (fun i => hv i.succ) he'
    funext i
    exact Fin.cases hh (fun j => congrFun h j) i

lemma code_lt {b d : ℕ} {u : Fin d → ℕ} (hu : ∀ i, u i < b) :
    code b d u < b^d := by
  induction d with
  | zero => simp [code]
  | succ d ih =>
    have h := ih (fun i => hu i.succ)
    have hm := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h)
    have hh := hu 0
    simp only [code,pow_succ]
    rw [Nat.mul_comm (b^d) b, Nat.mul_succ] at *
    omega

lemma orthogonal_card {m d : ℕ} (u : Fin m → Fin d → ℝ)
    (hu : ∀ i, u i ≠ 0) (ho : ∀ i j, i ≠ j → ∑ t, u i t*u j t = 0) :
    m ≤ d := by
  classical
  have hi : LinearIndependent ℝ u := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have hzero (t : Fin d) : ∑ i, g i*u i t = 0 := by
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hg t
    have hz : ∑ i, g i * (∑ t, u i t*u j t) = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, hzero, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_eq_single j] at hz
    · rcases mul_eq_zero.mp hz with h | h
      · exact h
      · exfalso
        apply hu j
        funext t
        have hh := Finset.single_le_sum (f := fun t => u j t*u j t)
          (fun i _ => mul_self_nonneg (u j i)) (Finset.mem_univ t)
        rw [h] at hh
        simpa using (show u j t = 0 by nlinarith)
    · intro i _ h
      rw [ho i j h,mul_zero]
    · simp
  simpa [Module.finrank_fin_fun] using hi.fintype_card_le_finrank

def sphereSet (d q w : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun v : Fin d → Fin q => ∑ i, (v i).val^2 = w)).image
    (fun v => 4*code (2*q) d (fun i => (v i).val)+2)

lemma sphere_rep {d q w x : ℕ} (hx : x ∈ sphereSet d q w) :
    ∃ v : Fin d → ℕ, (∀ i, v i < q) ∧ (∑ i, v i^2 = w) ∧ x = 4*code (2*q) d v+2 := by
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hx
  exact ⟨fun i => (v i).val,fun i => (v i).isLt,(Finset.mem_filter.mp hv).2,he.symm⟩

set_option maxHeartbeats 2500000 in
lemma sphere_avoid {N d q k w : ℕ} (hq : 0 < q) (hk : 4*(d+1)+1 ≤ k) :
    ¬ HasPairwiseSums k (odds N ∪ sphereSet d q w) := by
  classical
  intro h
  obtain ⟨S,hS,hcl⟩ := has_clique h
  obtain ⟨T,hT,hTc,p,hp⟩ := parity_part (2*(d+1)+1) (by omega : 2*(2*(d+1)+1) ≤ S.card+1)
  obtain ⟨U,hU,hUc⟩ := Finset.exists_subset_card_eq hTc
  let eqv : Fin (2*(d+1)+1) ≃ U := (Finset.equivFinOfCardEq hUc).symm
  let f (i : Fin (2*(d+1)+1)) := (eqv i).val
  have fi : Function.Injective f := fun i j h => eqv.injective (Subtype.ext h)
  let root := f 0
  let x (i : Fin (d+1)) := f ⟨2*i.val+1, by omega⟩
  let y (i : Fin (d+1)) := f ⟨2*i.val+2, by omega⟩
  have fT (i) : f i ∈ T := hU (eqv i).property
  have nx (i) : x i ≠ root := fun he => by
    have hh := congrArg Fin.val (fi he)
    dsimp at hh
    omega
  have ny (i) : y i ≠ root := fun he => by
    have hh := congrArg Fin.val (fi he)
    dsimp at hh
    omega
  have nxy (i j) : x i ≠ y j := fun he => by
    have hh := congrArg Fin.val (fi he)
    dsimp at hh
    omega
  have nxx (i j) (hij : i ≠ j) : x i ≠ x j := fun he => by
    have hh := congrArg Fin.val (fi he)
    dsimp at hh
    exact hij (Fin.ext (by omega))
  have nyy (i j) (hij : i ≠ j) : y i ≠ y j := fun he => by
    have hh := congrArg Fin.val (fi he)
    dsimp at hh
    exact hij (Fin.ext (by omega))
  have rep (a b : ℕ) (h : a ∈ T ∧ b ∈ T ∧ a ≠ b) :
      ∃ v : Fin d → ℕ, (∀ i, v i < q) ∧ (∑ i, v i^2 = w) ∧ a+b = 4*code (2*q) d v+2 := by
    apply sphere_rep
    rcases Finset.mem_union.mp (hcl.2 _ (hT h.1) _ (hT h.2.1) h.2.2) with hh | hh
    · have h₁ := hp _ h.1
      have h₂ := hp _ h.2.1
      have h₃ := (mem_odds.mp hh).1
      omega
    · exact hh
  let v (a b : ℕ) : Fin d → ℕ :=
    if h : a ∈ T ∧ b ∈ T ∧ a ≠ b then (rep a b h).choose else 0
  have vs (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
      (∀ i, v a b i < q) ∧ (∑ i, (v a b i)^2 = w) ∧
        a+b = 4*code (2*q) d (v a b)+2 := by
    simpa only [v,dif_pos (show a ∈ T ∧ b ∈ T ∧ a ≠ b from ⟨ha,hb,hab⟩)] using
      (rep a b ⟨ha,hb,hab⟩).choose_spec
  let good (a b : ℕ) := a ∈ T ∧ b ∈ T ∧ a ≠ b
  have rect (a b c e : ℕ) (hab : good a b) (hce : good c e) (hae : good a e)
      (hcb : good c b) (t : Fin d) :
      v a b t + v c e t = v a e t + v c b t := by
    obtain ⟨h₁,_,h₁'⟩ := vs a b hab.1 hab.2.1 hab.2.2
    obtain ⟨h₂,_,h₂'⟩ := vs c e hce.1 hce.2.1 hce.2.2
    obtain ⟨h₃,_,h₃'⟩ := vs a e hae.1 hae.2.1 hae.2.2
    obtain ⟨h₄,_,h₄'⟩ := vs c b hcb.1 hcb.2.1 hcb.2.2
    have hh : code (2*q) d (fun i => v a b i + v c e i) =
      code (2*q) d (fun i => v a e i + v c b i) := by
      simp only [code_add]
      omega
    exact congrFun (code_inj (by omega) (fun i => by have := h₁ i; have := h₂ i; omega)
      (fun i => by have := h₃ i; have := h₄ i; omega) hh) t
  have symm (a b : ℕ) (h : good a b) : v a b = v b a := by
    obtain ⟨h₁,_,he₁⟩ := vs a b h.1 h.2.1 h.2.2
    obtain ⟨h₂,_,he₂⟩ := vs b a h.2.1 h.1 h.2.2.symm
    exact code_inj (b := 2*q) (by omega) (fun i => by have := h₁ i; omega)
      (fun i => by have := h₂ i; omega) (by omega)
  let u (i : Fin (d+1)) (t : Fin d) := (v (x i) root t : ℝ) - v (y i) root t
  have gx (i) : good (x i) root := ⟨fT _,fT _,nx i⟩
  have gy (i) : good (y i) root := ⟨fT _,fT _,ny i⟩
  have hnon (i) : u i ≠ 0 := by
    intro he
    have hh : v (x i) root = v (y i) root := by
      funext t
      have ht := congrFun he t
      change (v (x i) root t : ℝ) - v (y i) root t = 0 at ht
      exact_mod_cast sub_eq_zero.mp ht
    have ha := (vs _ _ (gx i).1 (gx i).2.1 (gx i).2.2).2.2
    have hb := (vs _ _ (gy i).1 (gy i).2.1 (gy i).2.2).2.2
    rw [hh] at ha
    exact nxy i i (by omega)
  have ho (i j) (hij : i ≠ j) : ∑ t, u i t * u j t = 0 := by
    have h₁ : good (x i) (x j) := ⟨fT _,fT _,nxx i j hij⟩
    have h₂ : good (x i) (y j) := ⟨fT _,fT _,nxy i j⟩
    have h₃ : good (y i) (x j) := ⟨fT _,fT _,(nxy j i).symm⟩
    have h₄ : good (y i) (y j) := ⟨fT _,fT _,nyy i j hij⟩
    have norm (a b) (h : good a b) : ∑ t, (v a b t : ℝ)^2 = (w : ℝ) := by
      exact_mod_cast (vs a b h.1 h.2.1 h.2.2).2.1
    have ht (t : Fin d) :
        2*(u i t*u j t) = (v (x i) (x j) t : ℝ)^2 + (v (y i) (y j) t : ℝ)^2 -
          (v (x i) (y j) t : ℝ)^2 - (v (y i) (x j) t : ℝ)^2 := by
      have r₁ := rect (x i) (x j) (y i) root h₁ (gy i) (gx i) h₃ t
      have r₂ := rect (x i) (x j) (y i) (y j) h₁ h₄ h₂ h₃ t
      have r₃ := rect (x j) (x i) (y j) root
        ⟨h₁.2.1,h₁.1,h₁.2.2.symm⟩ (gy j) (gx j)
        ⟨h₂.2.1,h₂.1,h₂.2.2.symm⟩ t
      rw [symm (x j) (x i) ⟨h₁.2.1,h₁.1,h₁.2.2.symm⟩,
        symm (y j) (x i) ⟨h₂.2.1,h₂.1,h₂.2.2.symm⟩] at r₃
      have hcast {a b c e : ℕ} (he : a+b=c+e) :
          (a : ℝ)+b=c+e := by exact_mod_cast he
      have hI : u i t = (v (x i) (x j) t : ℝ) - v (y i) (x j) t := by
        dsimp [u]
        linarith only [hcast r₁]
      have hJ : u j t = (v (x i) (x j) t : ℝ) - v (x i) (y j) t := by
        dsimp [u]
        linarith only [hcast r₃]
      have hD : (v (y i) (y j) t : ℝ) =
          (v (x i) (y j) t : ℝ) + v (y i) (x j) t - v (x i) (x j) t := by
        linarith only [hcast r₂]
      rw [hI,hJ,hD]
      ring
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => ht t)
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      norm _ _ h₁,norm _ _ h₂,norm _ _ h₃,norm _ _ h₄] at hh
    linarith
  have hbad := orthogonal_card u hnon ho
  omega

end E866

namespace E866

lemma sphere_large (d q : ℕ) :
    ∃ w : ℕ, q^d ≤ (d*q^2+1)*(sphereSet d q w).card := by
  classical
  let R := Finset.range (d*q^2+1)
  let f (v : Fin d → Fin q) := ∑ i, (v i).val^2
  let F (w : ℕ) := Finset.univ.filter (fun v => f v = w)
  have hr : R.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image R (fun w => (F w).card) hr
  have hf (v : Fin d → Fin q) (_ : v ∈ Finset.univ) : f v ∈ R := by
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    calc
      _ ≤ ∑ _ : Fin d, q^2 :=
        Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (v i).isLt.le 2)
      _ = _ := by simp
  have hcard := Finset.card_le_mul_card_image_of_maps_to hf (F w).card hmax
  have hc : (Finset.univ : Finset (Fin d → Fin q)).card = q^d := by
    simp [Fintype.card_pi]
  rw [hc,Finset.card_range] at hcard
  have hs : (sphereSet d q w).card = (F w).card := by
    unfold sphereSet
    apply Finset.card_image_of_injective
    intro v u h
    dsimp at h
    have hh : code (2*q) d (fun i => (v i).val) =
        code (2*q) d (fun i => (u i).val) := by omega
    by_cases hq : q = 0
    · funext i
      exact ((v i).isLt.not_ge (by omega)).elim
    · have he := code_inj (by omega : 0 < 2*q)
        (fun i => by have := (v i).isLt; omega) (fun i => by have := (u i).isLt; omega) hh
      exact funext (fun i => Fin.ext (congrFun he i))
  use w
  rw [hs,mul_comm]
  exact hcard

lemma sphere_lower {N d q k : ℕ} (hd : 2 ≤ d) (hq : 0 < q)
    (hk : 4*(d+1)+1 ≤ k) (hN : 2*(2*q)^d ≤ N) :
    (q : ℝ)^(d-2) < ((d : ℝ)+1)*(g k N : ℝ) := by
  obtain ⟨w,hw⟩ := sphere_large d q
  have hg := bad_evens (E := sphereSet d q w) (fun x hx => by
    obtain ⟨v,hv,_,rfl⟩ := sphere_rep hx
    have hh := code_lt (b := 2*q) (u := v) (fun i => by have := hv i; omega)
    omega) (sphere_avoid hq hk (N := N) (w := w))
  have hg' : ((sphereSet d q w).card : ℝ) < g k N := by exact_mod_cast hg
  have hw' : (q : ℝ)^d ≤ ((d : ℝ)*(q : ℝ)^2+1)*((sphereSet d q w).card : ℝ) := by
    exact_mod_cast hw
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : (1 : ℝ) ≤ (q : ℝ)^2 := by nlinarith
  have hh : (q : ℝ)^d < ((d : ℝ)+1)*(q : ℝ)^2*(g k N : ℝ) := by
    calc
      _ ≤ _ := hw'
      _ < ((d : ℝ)*(q : ℝ)^2+1)*(g k N : ℝ) := mul_lt_mul_of_pos_left hg' (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hp : (q : ℝ)^d = (q : ℝ)^(d-2)*(q : ℝ)^2 := by
    rw [← pow_add,Nat.sub_add_cancel hd]
  rw [hp, mul_right_comm] at hh
  exact lt_of_mul_lt_mul_right hh (by positivity)

lemma lower_general (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1-ε) < (g k N : ℝ) := by
  obtain ⟨d,hd'⟩ := exists_nat_gt (max 2 (2/ε))
  have hdR : (2 : ℝ) < d := (le_max_left _ _).trans_lt hd'
  have hd : 2 ≤ d := by exact_mod_cast hdR.le
  have hdp : 0 < (d : ℝ) := by linarith
  have hε' : 0 < ε-2/(d : ℝ) := by
    have hh := (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hd')
    exact sub_pos.mpr ((div_lt_iff₀ hdp).2 (by linarith))
  let a : ℝ := 1/(d : ℝ)
  let m := d-2
  let C := (8 : ℝ)^m*((d : ℝ)+1)
  refine ⟨4*(d+1)+1,fun k hk => ?_⟩
  filter_upwards [eventually_rpow a (by dsimp [a]; positivity) 8,
    eventually_rpow (ε-2/(d : ℝ)) hε' C, eventually_ge_atTop (1 : ℕ)] with N h8 hC hN
  let x := (N : ℝ)^a
  let q := ⌊x/4⌋₊
  have hx : 8 ≤ x := h8
  have hq₁ : (q : ℝ) ≤ x/4 := Nat.floor_le (by positivity)
  have hq₂ : x/4 < (q : ℝ)+1 := Nat.lt_floor_add_one _
  have hq : 0 < q := by
    have hh : (1 : ℝ) ≤ x/4 := by linarith
    have hh' : ((1 : ℕ) : ℝ) ≤ x/4 := by simpa only [Nat.cast_one] using hh
    exact Nat.le_floor hh'
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hxd : x^d = (N : ℝ) := by
    dsimp [x,a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
      show 1/(d : ℝ)*(d : ℝ) = 1 by field_simp, Real.rpow_one]
  have hxm : x^m = (N : ℝ)^(1-2/(d : ℝ)) := by
    dsimp [x,a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 1
    dsimp [m]
    rw [Nat.cast_sub hd]
    norm_num
    field_simp
  have hqN : 2*(2*q)^d ≤ N := by
    have h₁ : (2 : ℝ) ≤ (2 : ℝ)^d := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ d))
    have h₂ : (4*(q : ℝ))^d ≤ x^d := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h₃ : (4*(q : ℝ))^d = (2 : ℝ)^d * (2*(q : ℝ))^d := by rw [← mul_pow]; congr 1; ring
    rw [hxd,h₃] at h₂
    exact_mod_cast ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans h₂ :
      (2 : ℝ)*(2*(q : ℝ))^d ≤ N)
  have hgl := sphere_lower hd hq hk hqN
  have hcomp : ((d : ℝ)+1)*(N : ℝ)^(1-ε) ≤ (q : ℝ)^m := by
    have h₁ := mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hNpos.le (1-ε))
    rw [← Real.rpow_add hNpos, show (1-ε)+(ε-2/(d : ℝ)) = 1-2/(d : ℝ) by ring, ← hxm] at h₁
    have h₂ : x^m ≤ (8*(q : ℝ))^m :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [mul_pow] at h₂
    dsimp [C] at h₁
    apply le_of_mul_le_mul_left _ (show 0 < (8 : ℝ)^m by positivity)
    calc
      (8 : ℝ)^m * (((d : ℝ)+1)*(N : ℝ)^(1-ε)) =
          (N : ℝ)^(1-ε)*((8 : ℝ)^m*((d : ℝ)+1)) := by ring
      _ ≤ _ := h₁.trans h₂
  exact lt_of_mul_lt_mul_left (hcomp.trans_lt hgl) (by positivity)

end E866
theorem OMA.solution : type_of% @OMA.S_erdos_866.main := by
  exact ⟨E866.eventually_three, E866.upper_four,
    E866.upper_five.antisymm E866.log_lower,
    E866.upper_six.antisymm E866.sqrt_lower,
    fun k _ => E866.upper_general k, E866.lower_general⟩
