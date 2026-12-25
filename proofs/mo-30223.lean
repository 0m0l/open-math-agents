import OMAStatements.S_mo_30223
import Mathlib

open OMA.S_mo_30223

namespace OMA30223

lemma dihedral_len_le {m : Option ℕ} (w : Dihedral m) (M : ℕ) (hM : m = some M) :
    rawLen w.1 ≤ M := by
  cases hw1 : w.1 with
  | e => simp [rawLen]
  | word k b =>
    have hw := w.2
    rw [hw1] at hw
    exact (hw M hM).1

lemma mulLeft_preserves (m : Option ℕ) (hm : ∀ M, m = some M → 2 ≤ M)
    (a : Bool) (w : DihedralRaw) (hw : isDihedralElem m w) :
    isDihedralElem m (mulLeftRaw m a w) := by
  cases w with
  | e =>
    intro M hM
    have h2 := hm M hM
    exact ⟨by omega, fun h => by omega⟩
  | word k b =>
    cases k with
    | zero =>
      dsimp [mulLeftRaw]
      split_ifs with h1 h2
      · trivial
      · intro M hM; rw [h2] at hM; cases hM; exact ⟨by omega, fun _ => rfl⟩
      · intro M hM
        have h2' := hm M hM
        have hne : M ≠ 2 := fun h => h2 (h ▸ hM)
        exact ⟨by omega, fun h => by omega⟩
    | succ k =>
      dsimp [mulLeftRaw]
      split_ifs with h1 h2 h3
      · intro M hM; rw [h1] at hM; cases hM; exact ⟨by omega, fun h => by omega⟩
      · intro M hM
        have ⟨hle, _⟩ := hw M hM
        have hne : M ≠ k + 2 := fun h => h1 (h ▸ hM)
        exact ⟨by omega, fun h => by omega⟩
      · intro M hM; rw [h3] at hM; cases hM; exact ⟨by omega, fun _ => rfl⟩
      · intro M hM
        have ⟨hle, _⟩ := hw M hM
        have hne1 : M ≠ k + 2 := fun h => h1 (h ▸ hM)
        have hne3 : M ≠ k + 3 := fun h => h3 (h ▸ hM)
        exact ⟨by omega, fun h => by omega⟩

lemma mulLeft_invol (m : Option ℕ) (hm : ∀ M, m = some M → 2 ≤ M)
    (a : Bool) (w : DihedralRaw) (hw : isDihedralElem m w) :
    mulLeftRaw m a (mulLeftRaw m a w) = w := by
  cases w with
  | e =>
    dsimp [mulLeftRaw]
    simp
  | word k b =>
    cases k with
    | zero =>
      dsimp [mulLeftRaw]
      by_cases h1 : a = b
      · subst h1; simp [mulLeftRaw]
      · by_cases h2 : m = some 2
        · have hb : b = !a := by cases a <;> cases b <;> simp_all
          subst hb
          simp [h1, h2, mulLeftRaw]
        · simp [h1, h2]
          cases a <;> cases b <;> simp_all
    | succ k =>
      by_cases htop : m = some (k + 2)
      · have hb : b = false := (hw (k + 2) htop).2 rfl
        subst hb
        dsimp [mulLeftRaw]
        rw [if_pos htop]
        cases k with
        | zero => cases a <;> simp [mulLeftRaw, htop]
        | succ k' =>
          have hne : m ≠ some (k' + 2) := by rw [htop]; simp
          cases a <;> simp [mulLeftRaw, htop, hne]
      · by_cases h1 : a = b
        · subst h1
          dsimp [mulLeftRaw]
          rw [if_neg htop, if_pos rfl]
          cases k with
          | zero =>
            have hne2 : m ≠ some 2 := fun h => htop h
            cases a <;> simp [hne2]
          | succ k' =>
            have hne2 : m ≠ some (k' + 2) := fun h => by
              have hle := (hw (k' + 2) h).1; simp [rawLen] at hle
            cases a <;> simp [hne2, htop]
        · by_cases h3 : m = some (k + 3)
          · have hb : b = !a := by cases a <;> cases b <;> simp_all
            subst hb
            dsimp [mulLeftRaw]
            rw [if_neg htop, if_neg h1, if_pos h3]
            dsimp [mulLeftRaw]
            rw [if_pos h3]
          · dsimp [mulLeftRaw]
            rw [if_neg htop, if_neg h1, if_neg h3]
            have hne : m ≠ some (k + 3) := h3
            cases a <;> cases b <;> simp_all [mulLeftRaw]

lemma mulLeft_len (m : Option ℕ) (a : Bool) (w : DihedralRaw) :
    rawLen (mulLeftRaw m a w) + 1 = rawLen w ∨ rawLen w + 1 = rawLen (mulLeftRaw m a w) := by
  cases w with
  | e => right; rfl
  | word k b =>
    cases k with
    | zero => dsimp [mulLeftRaw]; split_ifs <;> [left; right; right] <;> rfl
    | succ k => dsimp [mulLeftRaw]; split_ifs <;> [left; left; right; right] <;> rfl

lemma exists_descent (m : Option ℕ) (w : Dihedral m) (hw : w.1 ≠ DihedralRaw.e) :
    ∃ a : Bool, rawLen (mulLeftRaw m a w.1) + 1 = rawLen w.1 := by
  cases hw1 : w.1 with
  | e => exact absurd hw1 hw
  | word k b =>
    refine ⟨b, ?_⟩
    cases k with
    | zero => simp [mulLeftRaw, rawLen]
    | succ k => dsimp [mulLeftRaw, rawLen]; split_ifs <;> simp_all [rawLen]

-- Key uniqueness fact: at any given length `k < rawLen w`, if `a w < w` and `a x > x`,
-- and `rawLen x = rawLen w - 1`, then `x = mulLeftRaw m a w`!
lemma eq_of_same_len_ascent_descent (m : Option ℕ) (hm : ∀ M, m = some M → 2 ≤ M)
    (a : Bool) (x w : Dihedral m)
    (hw : rawLen (mulLeftRaw m a w.1) + 1 = rawLen w.1)
    (hx : rawLen x.1 < rawLen (mulLeftRaw m a x.1))
    (hlen : rawLen x.1 + 1 = rawLen w.1) :
    x.1 = mulLeftRaw m a w.1 := by
  cases hw1 : w.1 with
  | e => simp [hw1, rawLen] at hlen
  | word k b =>
    cases hx1 : x.1 with
    | e =>
      have hk : k = 0 := by simp [hw1, hx1, rawLen] at hlen; omega
      subst hk
      have hab : a = b := by
        rw [hw1, rawLen] at hw
        dsimp [mulLeftRaw] at hw
        by_contra hne
        split_ifs at hw <;> simp [rawLen] at hw
      subst hab; simp [mulLeftRaw]
    | word j c =>
      have hjk : k = j + 1 := by simp [hw1, hx1, rawLen] at hlen; omega
      subst hjk
      have hne_top_x : ∀ M, m = some M → j + 1 ≠ M := fun M hM heq => by
        have hle := dihedral_len_le w M hM
        rw [hw1, rawLen] at hle; omega
      have hca : c ≠ a := by
        intro hca; subst hca
        rw [hx1] at hx
        cases j with
        | zero => simp [mulLeftRaw, rawLen] at hx
        | succ j' =>
          have hnt : m ≠ some (j' + 2) := fun h => hne_top_x (j' + 2) h rfl
          dsimp [mulLeftRaw] at hx
          rw [if_neg hnt, if_pos rfl] at hx
          simp [rawLen] at hx
      have hc_eq : c = !a := by cases a <;> cases c <;> simp_all
      by_cases htop : m = some (j + 2)
      · rw [mulLeftRaw, if_pos htop, hc_eq]
      · have hba : b = a := by
          rw [hw1] at hw
          dsimp [mulLeftRaw] at hw
          rw [if_neg htop] at hw
          by_contra hne
          have hne' : a ≠ b := fun h => hne h.symm
          rw [if_neg hne'] at hw
          split_ifs at hw <;> simp [rawLen] at hw
        rw [mulLeftRaw, if_neg htop, if_pos hba.symm, hba, hc_eq]

lemma klRPoly_rec (d : ℕ) :
    klRPoly (d + 3) = Polynomial.X * klRPoly (d + 1) + (Polynomial.X - 1) * klRPoly (d + 2) := by
  dsimp [klRPoly]
  have hS : ∀ k : ℕ, klS (k + 2) = Polynomial.X * klS k + (Polynomial.X - 1) * klS (k + 1) := by
    intro k; dsimp [klS]; ring
  rw [hS (d + 1)]; ring

lemma klS_pair_sum (k : ℕ) : klS (k + 2) + klS (k + 1) = Polynomial.X ^ (k + 1) := by
  induction k with
  | zero => dsimp [klS]; ring
  | succ j ih =>
    calc klS (j + 3) + klS (j + 2)
        = (Polynomial.X * klS (j + 2) + (-1 : Polynomial ℤ) ^ (j + 2)) +
          (Polynomial.X * klS (j + 1) + (-1 : Polynomial ℤ) ^ (j + 1)) := rfl
      _ = Polynomial.X * (klS (j + 2) + klS (j + 1)) +
          ((-1 : Polynomial ℤ) ^ (j + 2) + (-1 : Polynomial ℤ) ^ (j + 1)) := by ring
      _ = Polynomial.X * Polynomial.X ^ (j + 1) + 0 := by
          rw [ih]; congr 1; rw [pow_succ]; ring
      _ = Polynomial.X ^ (j + 2) := by ring

lemma klRPoly_pair_sum (d : ℕ) :
    klRPoly (d + 1) + klRPoly d =
    Polynomial.X ^ (d + 1) - (if d = 0 then 0 else Polynomial.X ^ d) := by
  cases d with
  | zero => dsimp [klRPoly, klS]; ring
  | succ k =>
    dsimp [klRPoly]
    calc (Polynomial.X - 1) * klS (k + 2) + (Polynomial.X - 1) * klS (k + 1)
        = (Polynomial.X - 1) * (klS (k + 2) + klS (k + 1)) := by ring
      _ = (Polynomial.X - 1) * Polynomial.X ^ (k + 1) := by rw [klS_pair_sum]
      _ = Polynomial.X ^ (k + 2) - Polynomial.X ^ (k + 1) := by ring

lemma mem_bruhatInterval_iff (m : Option ℕ) (x w y : Dihedral m) :
    y ∈ bruhatInterval m x w ↔ bruhat x y ∧ bruhat y w := by
  unfold bruhatInterval
  rw [Finset.mem_filterMap]
  constructor
  · rintro ⟨⟨r, hr⟩, _, hsome⟩
    by_cases h1 : isDihedralElem m r
    · rw [dif_pos h1] at hsome
      dsimp only at hsome
      by_cases h2 : bruhat x ⟨r, h1⟩ ∧ bruhat ⟨r, h1⟩ w
      · rw [if_pos h2] at hsome; cases hsome; exact h2
      · rw [if_neg h2] at hsome; cases hsome
    · rw [dif_neg h1] at hsome; cases hsome
  · rintro ⟨hxy, hyw⟩
    have hy_le : rawLen y.1 ≤ rawLen w.1 := by
      rcases hyw with rfl | hlt
      · exact le_refl _
      · exact le_of_lt hlt
    have hmem_raw : y.1 ∈ (Finset.range (rawLen w.1 + 1)).biUnion fun len =>
        match len with
        | 0 => {DihedralRaw.e}
        | k + 1 => {DihedralRaw.word k false, DihedralRaw.word k true} := by
      rw [Finset.mem_biUnion]
      refine ⟨rawLen y.1, Finset.mem_range.mpr (by omega), ?_⟩
      cases y.1 with
      | e => simp [rawLen]
      | word k b => cases b <;> simp [rawLen]
    refine ⟨⟨y.1, hmem_raw⟩, Finset.mem_attach _ _, ?_⟩
    rw [dif_pos y.2, if_pos ⟨hxy, hyw⟩]

lemma bruhatInterval_sum_klR (m : Option ℕ) (hm : ∀ M, m = some M → 2 ≤ M)
    (x w : Dihedral m) (hxw : bruhat x w) :
    ∑ y ∈ bruhatInterval m x w, klR x y = Polynomial.X ^ (rawLen w.1 - rawLen x.1) := by
  rcases hxw with rfl | hlt
  · have hsing : bruhatInterval m x x = {x} := by
      ext y; rw [mem_bruhatInterval_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h1 with rfl | hlt1
        · rfl
        · rcases h2 with rfl | hlt2
          · exact absurd hlt1 (Nat.lt_irrefl _)
          · omega
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    rw [hsing, Finset.sum_singleton, klR, if_pos (by simp [bruhat])]
    simp [klRPoly]
  · -- Partition `bruhatInterval m x w` by `rawLen y.1`!
    have hlen_lt : rawLen x.1 < rawLen w.1 := hlt
    have hbij : ∀ len : ℕ, rawLen x.1 < len → len < rawLen w.1 →
        ∑ y ∈ (bruhatInterval m x w).filter (fun y => rawLen y.1 = len), klR x y =
        2 * klRPoly (len - rawLen x.1) := by
      intro len hgt hlt'
      have hlen_pos : ∃ k, len = k + 1 := ⟨len - 1, by omega⟩
      obtain ⟨k, hk⟩ := hlen_pos
      have hf_el : isDihedralElem m (DihedralRaw.word k false) := fun M hM => by
        have hle := dihedral_len_le w M hM; exact ⟨by omega, fun _ => rfl⟩
      have ht_el : isDihedralElem m (DihedralRaw.word k true) := fun M hM => by
        have hle := dihedral_len_le w M hM; exact ⟨by omega, fun h => by omega⟩
      let yf : Dihedral m := ⟨DihedralRaw.word k false, hf_el⟩
      let yt : Dihedral m := ⟨DihedralRaw.word k true, ht_el⟩
      have hne : yf ≠ yt := fun h => by
        have := congrArg Subtype.val h; simp [yf, yt] at this
      have hset : (bruhatInterval m x w).filter (fun y => rawLen y.1 = len) = {yf, yt} := by
        ext y
        simp only [Finset.mem_filter, mem_bruhatInterval_iff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hyl⟩
          cases hy1 : y.1 with
          | e => simp [hy1, rawLen] at hyl; omega
          | word j b =>
            have hjk : j = k := by simp [hy1, rawLen] at hyl; omega
            subst hjk
            cases b
            · left; exact Subtype.ext hy1
            · right; exact Subtype.ext hy1
        · rintro (rfl | rfl)
          · exact ⟨⟨Or.inr (show rawLen x.1 < k + 1 by omega), Or.inr (show k + 1 < rawLen w.1 by omega)⟩,
              by show k + 1 = len; omega⟩
          · exact ⟨⟨Or.inr (show rawLen x.1 < k + 1 by omega), Or.inr (show k + 1 < rawLen w.1 by omega)⟩,
              by show k + 1 = len; omega⟩
      rw [hset, Finset.sum_pair hne]
      have h1 : klR x yf = klRPoly (len - rawLen x.1) := by
        dsimp only [klR]
        have hb : bruhat x yf := Or.inr (show rawLen x.1 < rawLen yf.1 by show rawLen x.1 < k + 1; omega)
        rw [if_pos hb]
        congr 1; show k + 1 - rawLen x.1 = len - rawLen x.1; omega
      have h2 : klR x yt = klRPoly (len - rawLen x.1) := by
        dsimp only [klR]
        have hb : bruhat x yt := Or.inr (show rawLen x.1 < rawLen yt.1 by show rawLen x.1 < k + 1; omega)
        rw [if_pos hb]
        congr 1; show k + 1 - rawLen x.1 = len - rawLen x.1; omega
      rw [h1, h2]; ring
    have hlow : (bruhatInterval m x w).filter (fun y => rawLen y.1 = rawLen x.1) = {x} := by
      ext y; simp only [Finset.mem_filter, mem_bruhatInterval_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hxy, _⟩, hyl⟩
        rcases hxy with rfl | hlt'
        · rfl
        · omega
      · rintro rfl; exact ⟨⟨Or.inl rfl, Or.inr hlt⟩, rfl⟩
    have hhigh : (bruhatInterval m x w).filter (fun y => rawLen y.1 = rawLen w.1) = {w} := by
      ext y; simp only [Finset.mem_filter, mem_bruhatInterval_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hyw⟩, hyl⟩
        rcases hyw with rfl | hlt'
        · rfl
        · omega
      · rintro rfl; exact ⟨⟨Or.inr hlt, Or.inl rfl⟩, rfl⟩
    have hpart : ∑ y ∈ bruhatInterval m x w, klR x y =
        ∑ len ∈ Finset.Icc (rawLen x.1) (rawLen w.1),
          ∑ y ∈ (bruhatInterval m x w).filter (fun y => rawLen y.1 = len), klR x y := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun y hy => ?_) _
      obtain ⟨hxy, hyw⟩ := (mem_bruhatInterval_iff m x w y).mp hy
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · rcases hxy with rfl | h; exact le_refl _; exact le_of_lt h
      · rcases hyw with rfl | h; exact le_refl _; exact le_of_lt h
    rw [hpart]
    have hshift : ∑ len ∈ Finset.Icc (rawLen x.1) (rawLen w.1),
          ∑ y ∈ (bruhatInterval m x w).filter (fun y => rawLen y.1 = len), klR x y =
        ∑ k ∈ Finset.range (rawLen w.1 - rawLen x.1 + 1),
          (if k = 0 ∨ k = rawLen w.1 - rawLen x.1 then klRPoly k else 2 * klRPoly k) := by
      refine Finset.sum_bij (fun len _ => len - rawLen x.1) ?_ ?_ ?_ ?_
      · intro len hlen
        have ⟨h1, h2⟩ := Finset.mem_Icc.mp hlen
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        have ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
        have ⟨hb1, _⟩ := Finset.mem_Icc.mp hb
        omega
      · intro k hk
        have hlt' := Finset.mem_range.mp hk
        exact ⟨rawLen x.1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro len hlen
        have ⟨h1, h2⟩ := Finset.mem_Icc.mp hlen
        by_cases h0 : len = rawLen x.1
        · subst h0; simp [hlow, klR, bruhat, klRPoly]
        · by_cases ht : len = rawLen w.1
          · subst ht
            rw [if_pos (Or.inr rfl), hhigh, Finset.sum_singleton]
            dsimp only [klR]; rw [if_pos (show bruhat x w from Or.inr hlt)]
          · have hgt : rawLen x.1 < len := by omega
            have hlt' : len < rawLen w.1 := by omega
            have hne0 : len - rawLen x.1 ≠ 0 := by omega
            have hnet : len - rawLen x.1 ≠ rawLen w.1 - rawLen x.1 := by omega
            rw [if_neg (by tauto)]
            exact hbij len hgt hlt'
    rw [hshift]
    have htele : ∀ d : ℕ, 0 < d →
        ∑ k ∈ Finset.range (d + 1), (if k = 0 ∨ k = d then klRPoly k else 2 * klRPoly k) =
        Polynomial.X ^ d := by
      intro d hd
      induction d with
      | zero => omega
      | succ d ih =>
        cases d with
        | zero =>
          simp [Finset.sum_range_succ, klRPoly, klS]
        | succ k =>
          have ih' := ih (Nat.succ_pos k)
          rw [Finset.sum_range_succ]
          rw [if_pos (Or.inr rfl)]
          have hsplit : ∑ j ∈ Finset.range (k + 2),
              (if j = 0 ∨ j = k + 2 then klRPoly j else 2 * klRPoly j) =
              (∑ j ∈ Finset.range (k + 2),
                (if j = 0 ∨ j = k + 1 then klRPoly j else 2 * klRPoly j)) +
              klRPoly (k + 1) := by
            conv_lhs => rw [Finset.sum_range_succ]
            conv_rhs => rw [Finset.sum_range_succ]
            rw [if_neg (by omega : ¬ (k + 1 = 0 ∨ k + 1 = k + 2)), if_pos (Or.inr rfl)]
            have hcongr : ∑ j ∈ Finset.range (k + 1),
                (if j = 0 ∨ j = k + 2 then klRPoly j else 2 * klRPoly j) =
                ∑ j ∈ Finset.range (k + 1),
                (if j = 0 ∨ j = k + 1 then klRPoly j else 2 * klRPoly j) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj' := Finset.mem_range.mp hj
              by_cases hj0 : j = 0 <;> simp [hj0, show j ≠ k + 2 by omega, show j ≠ k + 1 by omega]
            rw [hcongr]; ring
          rw [hsplit, ih', add_assoc, add_comm (klRPoly (k + 1)) (klRPoly (k + 2)),
            klRPoly_pair_sum (k + 1)]
          simp only [Nat.succ_ne_zero, ↓reduceIte]; ring
    exact htele (rawLen w.1 - rawLen x.1) (by omega)

lemma klBar_const_one (d : ℕ) : klBar d 1 = Polynomial.X ^ d := by
  unfold klBar
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [Polynomial.coeff_one, if_neg hi, map_zero, zero_mul]
  · simp

lemma klBar_eq_of_deg_lt (d : ℕ) (p : Polynomial ℤ)
    (hdeg : 2 * p.natDegree < d) (hbar : klBar d p = p) : p = 0 := by
  ext i
  rw [Polynomial.coeff_zero]
  by_cases hi : p.natDegree < i
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt hi
  · rw [← hbar]
    change (∑ j ∈ Finset.range (d + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ (d - j)).coeff i = 0
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with heq
    · have hgt : p.natDegree < j := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
    · rfl

lemma klBar_sub (d : ℕ) (p q : Polynomial ℤ) : klBar d (p - q) = klBar d p - klBar d q := by
  unfold klBar
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_sub, map_sub, sub_mul]

set_option maxHeartbeats 800000 in
lemma kl_uniqueness (m : Option ℕ) (hm : ∀ M, m = some M → 2 ≤ M)
    (P : Dihedral m → Dihedral m → Polynomial ℤ) (hP : IsKLSystem m P) :
    ∀ x w : Dihedral m, P x w = if bruhat x w then 1 else 0 := by
  obtain ⟨hdiag, hout, hdeg, hrec⟩ := hP
  have hmain : ∀ (d : ℕ) (x w : Dihedral m),
      rawLen w.1 - rawLen x.1 = d → P x w = if bruhat x w then 1 else 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x w hd
      by_cases hxw : bruhat x w
      · rw [if_pos hxw]
        by_cases heq : x = w
        · subst heq; exact hdiag x
        · have hlt : rawLen x.1 < rawLen w.1 := hxw.resolve_left heq
          have hd_pos : 0 < d := by omega
          have hP_rec := hrec x w hxw
          have hx_mem : x ∈ bruhatInterval m x w :=
            (mem_bruhatInterval_iff m x w x).mpr ⟨Or.inl rfl, hxw⟩
          have hsplit : ∑ y ∈ bruhatInterval m x w, klR x y * P y w =
              klR x x * P x w + ∑ y ∈ (bruhatInterval m x w).erase x, klR x y * P y w :=
            (Finset.add_sum_erase (bruhatInterval m x w) (fun y => klR x y * P y w) hx_mem).symm
          have htail : ∑ y ∈ (bruhatInterval m x w).erase x, klR x y * P y w =
              ∑ y ∈ (bruhatInterval m x w).erase x, klR x y := by
            refine Finset.sum_congr rfl fun y hy => ?_
            have hy_ne : y ≠ x := (Finset.mem_erase.mp hy).1
            have ⟨hxy, hyw⟩ := (mem_bruhatInterval_iff m x w y).mp (Finset.mem_erase.mp hy).2
            have hylt : rawLen x.1 < rawLen y.1 := hxy.resolve_left hy_ne.symm
            have hsub_lt : rawLen w.1 - rawLen y.1 < d := by omega
            have hPy : P y w = 1 := by
              rw [ih (rawLen w.1 - rawLen y.1) hsub_lt y w rfl, if_pos hyw]
            rw [hPy, mul_one]
          have h1_sum : ∑ y ∈ bruhatInterval m x w, klR x y = Polynomial.X ^ d := by
            rw [← hd]; exact bruhatInterval_sum_klR m hm x w hxw
          have h1_split : klR x x + ∑ y ∈ (bruhatInterval m x w).erase x, klR x y = Polynomial.X ^ d := by
            rw [Finset.add_sum_erase (bruhatInterval m x w) (fun y => klR x y) hx_mem]
            exact h1_sum
          have hRxx : klR x x = 1 := by simp [klR, bruhat, klRPoly]
          rw [hsplit, htail, hRxx, one_mul, hd] at hP_rec
          rw [hRxx] at h1_split
          have hbar_diff : klBar d (P x w - 1) = P x w - 1 := by
            rw [klBar_sub, klBar_const_one, hP_rec]
            calc P x w + ∑ y ∈ (bruhatInterval m x w).erase x, klR x y - Polynomial.X ^ d
                = P x w + (∑ y ∈ (bruhatInterval m x w).erase x, klR x y -
                    (1 + ∑ y ∈ (bruhatInterval m x w).erase x, klR x y)) := by rw [h1_split]; ring
              _ = P x w - 1 := by ring
          have hdeg_diff : 2 * (P x w - 1).natDegree < d := by
            have h1 := hdeg x w heq hxw
            rw [hd] at h1
            have hle : (P x w - 1).natDegree ≤ max (P x w).natDegree (1 : Polynomial ℤ).natDegree :=
              Polynomial.natDegree_sub_le _ _
            simp only [Polynomial.natDegree_one, max_zero] at hle
            omega
          exact sub_eq_zero.mp (klBar_eq_of_deg_lt d (P x w - 1) hdeg_diff hbar_diff)
      · rw [if_neg hxw]; exact hout x w hxw
  intro x w; exact hmain (rawLen w.1 - rawLen x.1) x w rfl

lemma main_proof (m : Option ℕ) (hm : ∀ M, m = some M → 2 ≤ M) :
    (∀ a : Bool, ∀ w : Dihedral m, ∃ aw : Dihedral m, aw.1 = mulLeftRaw m a w.1 ∧
      mulLeftRaw m a aw.1 = w.1 ∧ (rawLen aw.1 + 1 = rawLen w.1 ∨ rawLen w.1 + 1 = rawLen aw.1)) ∧
    (∀ w : Dihedral m, w.1 ≠ DihedralRaw.e → ∃ a : Bool, rawLen (mulLeftRaw m a w.1) + 1 = rawLen w.1) ∧
    (∀ (x w : Dihedral m) (a : Bool), rawLen (mulLeftRaw m a w.1) + 1 = rawLen w.1 →
      ∀ (aw ax : Dihedral m), aw.1 = mulLeftRaw m a w.1 → ax.1 = mulLeftRaw m a x.1 →
      klR x w = if rawLen ax.1 < rawLen x.1 then klR ax aw
                else Polynomial.X * klR ax aw + (Polynomial.X - 1) * klR x aw) ∧
    (∀ x w : Dihedral m, bruhat x w →
      ∑ y ∈ bruhatInterval m x w, klR x y = Polynomial.X ^ (rawLen w.1 - rawLen x.1)) ∧
    IsKLSystem m (fun x w => if bruhat x w then 1 else 0) ∧
    (∀ P, IsKLSystem m P → ∀ x w : Dihedral m, P x w = if bruhat x w then 1 else 0) ∧
    (∀ P, IsKLSystem m P → ∀ x w : Dihedral m, bruhat x w → ∀ i : ℕ, 0 ≤ (P x w).coeff i) := by
  have h1 : ∀ a : Bool, ∀ w : Dihedral m, ∃ aw : Dihedral m, aw.1 = mulLeftRaw m a w.1 ∧
      mulLeftRaw m a aw.1 = w.1 ∧ (rawLen aw.1 + 1 = rawLen w.1 ∨ rawLen w.1 + 1 = rawLen aw.1) :=
    fun a w => ⟨⟨mulLeftRaw m a w.1, mulLeft_preserves m hm a w.1 w.2⟩, rfl,
      mulLeft_invol m hm a w.1 w.2, mulLeft_len m a w.1⟩
  have h3 : ∀ (x w : Dihedral m) (a : Bool), rawLen (mulLeftRaw m a w.1) + 1 = rawLen w.1 →
      ∀ (aw ax : Dihedral m), aw.1 = mulLeftRaw m a w.1 → ax.1 = mulLeftRaw m a x.1 →
      klR x w = if rawLen ax.1 < rawLen x.1 then klR ax aw
                else Polynomial.X * klR ax aw + (Polynomial.X - 1) * klR x aw := by
    intro x w a hw aw ax haw hax
    have haw_len : rawLen aw.1 + 1 = rawLen w.1 := by rwa [haw]
    have hstep := mulLeft_len m a x.1
    rw [← hax] at hstep
    by_cases hdesc : rawLen ax.1 < rawLen x.1
    · rw [if_pos hdesc]
      have hax_len : rawLen ax.1 + 1 = rawLen x.1 := hstep.resolve_right (by omega)
      have hbr : bruhat x w ↔ bruhat ax aw := by
        unfold bruhat; constructor
        · rintro (rfl | hlt)
          · left; exact Subtype.ext (by rw [hax, haw])
          · right; omega
        · rintro (heq | hlt)
          · left; apply Subtype.ext
            have := congrArg (mulLeftRaw m a) (congrArg Subtype.val heq)
            rw [hax, haw, mulLeft_invol m hm a x.1 x.2, mulLeft_invol m hm a w.1 w.2] at this
            exact this
          · right; omega
      by_cases hxw : bruhat x w
      · have haxaw : bruhat ax aw := hbr.mp hxw
        simp only [klR, hxw, haxaw, ↓reduceIte]; congr 1; omega
      · simp only [klR, hxw, mt hbr.mpr hxw, ↓reduceIte]
    · rw [if_neg hdesc]
      have hax_len : rawLen x.1 + 1 = rawLen ax.1 := hstep.resolve_left (by omega)
      by_cases hlt1 : rawLen x.1 < rawLen aw.1
      · have hxaw : bruhat x aw := Or.inr hlt1
        have hxw : bruhat x w := Or.inr (by omega)
        by_cases hlt2 : rawLen ax.1 < rawLen aw.1
        · have haxaw : bruhat ax aw := Or.inr hlt2
          simp only [klR, hxw, hxaw, haxaw, ↓reduceIte]
          obtain ⟨d, hd⟩ : ∃ d, rawLen w.1 - rawLen x.1 = d + 3 := ⟨rawLen w.1 - rawLen x.1 - 3, by omega⟩
          rw [hd, show rawLen aw.1 - rawLen ax.1 = d + 1 by omega,
            show rawLen aw.1 - rawLen x.1 = d + 2 by omega]
          exact klRPoly_rec d
        · have hne_axaw : ax ≠ aw := fun h => by
            have := congrArg (mulLeftRaw m a) (congrArg Subtype.val h)
            rw [hax, haw, mulLeft_invol m hm a x.1 x.2, mulLeft_invol m hm a w.1 w.2] at this
            have := congrArg rawLen this
            omega
          have haxaw : ¬ bruhat ax aw := by rintro (h | h); exact hne_axaw h; exact hlt2 h
          simp only [klR, hxw, hxaw, haxaw, ↓reduceIte, mul_zero, zero_add]
          rw [show rawLen w.1 - rawLen x.1 = 2 by omega, show rawLen aw.1 - rawLen x.1 = 1 by omega]
          dsimp [klRPoly, klS]; ring
      · by_cases heq : x = aw
        · have hxaw : bruhat x aw := Or.inl heq
          have hxw : bruhat x w := Or.inr (by
            have := congrArg (fun u : Dihedral m => rawLen u.1) heq; omega)
          have haxaw : ¬ bruhat ax aw := by
            rintro (h | h)
            · have := congrArg (fun u : Dihedral m => rawLen u.1) h
              have := congrArg (fun u : Dihedral m => rawLen u.1) heq; omega
            · have := congrArg (fun u : Dihedral m => rawLen u.1) heq; omega
          simp only [klR, hxw, hxaw, haxaw, ↓reduceIte, mul_zero, zero_add]
          have := congrArg (fun u : Dihedral m => rawLen u.1) heq
          rw [show rawLen w.1 - rawLen x.1 = 1 by omega, show rawLen aw.1 - rawLen x.1 = 0 by omega]
          dsimp [klRPoly, klS]; ring
        · have hxaw : ¬ bruhat x aw := by rintro (h | h); exact heq h; exact hlt1 h
          have haxaw : ¬ bruhat ax aw := by
            rintro (h | h)
            · have := congrArg (fun u : Dihedral m => rawLen u.1) h; omega
            · omega
          have hxw : ¬ bruhat x w := by
            rintro (rfl | hlt)
            · have : rawLen x.1 < rawLen (mulLeftRaw m a x.1) := by rw [← hax]; omega
              omega
            · have hlen_eq : rawLen x.1 + 1 = rawLen w.1 := by omega
              have hax_gt : rawLen x.1 < rawLen (mulLeftRaw m a x.1) := by rw [← hax]; omega
              have hx_eq := eq_of_same_len_ascent_descent m hm a x w hw hax_gt hlen_eq
              exact heq (Subtype.ext (by rw [hx_eq, haw]))
          simp only [klR, hxw, hxaw, haxaw, ↓reduceIte, mul_zero, add_zero]
  have h5 : IsKLSystem m (fun x w => if bruhat x w then 1 else 0) :=
    ⟨fun w => by simp [bruhat],
     fun x w h => by simp [h],
     fun x w hne hxw => by
       simp only [hxw, ↓reduceIte, Polynomial.natDegree_one, mul_zero]
       have hlt := hxw.resolve_left hne; omega,
     fun x w hxw => by
       dsimp only
       rw [if_pos hxw, klBar_const_one]
       have hcongr : ∑ y ∈ bruhatInterval m x w, klR x y * (if bruhat y w then 1 else 0) =
           ∑ y ∈ bruhatInterval m x w, klR x y :=
         Finset.sum_congr rfl fun y hy => by
           rw [if_pos ((mem_bruhatInterval_iff m x w y).mp hy).2, mul_one]
       rw [hcongr, bruhatInterval_sum_klR m hm x w hxw]⟩
  have h6 := kl_uniqueness m hm
  have h7 : ∀ P, IsKLSystem m P → ∀ x w : Dihedral m, bruhat x w → ∀ i : ℕ, 0 ≤ (P x w).coeff i := by
    intro P hP x w hxw i
    rw [h6 P hP x w, if_pos hxw, Polynomial.coeff_one]
    split_ifs <;> omega
  exact ⟨h1, exists_descent m, h3, bruhatInterval_sum_klR m hm, h5, h6, h7⟩

end OMA30223

theorem OMA.solution : type_of% @OMA.S_mo_30223.main := OMA30223.main_proof
