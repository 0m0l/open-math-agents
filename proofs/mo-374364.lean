import OMAStatements.S_mo_374364
import Mathlib

namespace OMA.P_mo_374364

open OMA.S_mo_374364

private lemma sum_z_plus_half (k : ℕ) (f : Fin (4 * k) → ℤ) :
    ∑ i : Fin (4 * k), ((f i : ℝ) + 1 / 2) = ((∑ i, f i + 2 * (k : ℤ) : ℤ) : ℝ) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast; ring

private lemma gammaLat_even_iff (k : ℕ) (hk : 1 ≤ k) :
    (∀ v ∈ gammaLat k, ∃ z : ℤ, dotProduct v v = 2 * z) ↔ Even k := by
  constructor
  · intro hev
    let s : Fin (4 * k) → ℝ := fun _ => 1 / 2
    have hs : s ∈ gammaLat k := by
      refine ⟨Or.inr fun _ => ⟨0, by simp [s]⟩, ⟨k, ?_⟩⟩
      simp only [s, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast; ring
    obtain ⟨z, hz⟩ := hev s hs
    have hdot : dotProduct s s = (k : ℝ) := by
      simp only [dotProduct, s, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hdot] at hz
    have hkz : (k : ℤ) = 2 * z := by exact_mod_cast hz
    have hk_nat : k = 2 * z.toNat := by omega
    exact ⟨z.toNat, by omega⟩
  · rintro ⟨q, rfl⟩ v ⟨hcoord, ⟨m, hm⟩⟩
    rcases hcoord with hz | hh
    · choose f hf using hz
      have hsum : ∑ i, f i = 2 * m := by
        have : ((∑ i, f i : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
          push_cast; simpa [← hf] using hm
        exact_mod_cast this
      have hmod : (∑ i, f i ^ 2) % 2 = (∑ i, f i) % 2 := by
        have : ∀ z : ℤ, z ^ 2 ≡ z [ZMOD 2] := fun z => by
          rcases Int.even_or_odd z with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · change (t + t) ^ 2 % 2 = (t + t) % 2
            rw [show (t + t) ^ 2 = 2 * (2 * t ^ 2) by ring]; omega
          · change (2 * t + 1) ^ 2 % 2 = (2 * t + 1) % 2
            rw [show (2 * t + 1) ^ 2 = 2 * (2 * t ^ 2 + 2 * t) + 1 by ring]; omega
        have hsum_mod : ∑ i, f i ^ 2 ≡ ∑ i, f i [ZMOD 2] :=
          Int.ModEq.sum fun i _ => this (f i)
        exact hsum_mod
      have hev_sq : 2 ∣ ∑ i, f i ^ 2 := by
        have : (∑ i, f i ^ 2) % 2 = 0 := by omega
        omega
      rcases hev_sq with ⟨z, hz2⟩
      refine ⟨z, ?_⟩
      have hdot : dotProduct v v = ((∑ i, f i ^ 2 : ℤ) : ℝ) := by
        simp only [dotProduct, hf, sq]; push_cast; rfl
      rw [hdot, hz2]; push_cast; rfl
    · choose f hf using hh
      have hsum : ∑ i, f i + 2 * (q + q : ℤ) = 2 * m := by
        have hcast : ((∑ i, f i + 2 * (q + q : ℤ) : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
          have hs := sum_z_plus_half (q + q) f
          have hv : ∑ i, ((f i : ℝ) + 1 / 2) = ∑ i, v i := Finset.sum_congr rfl fun i _ => (hf i).symm
          rw [hv, hm] at hs
          push_cast at hs ⊢
          linarith
        exact_mod_cast hcast
      have hsq_mod : (∑ i, (f i ^ 2 + f i)) % 2 = 0 := by
        have hz2 : ∀ z : ℤ, (z ^ 2 + z) % 2 = 0 := fun z => by
          rcases Int.even_or_odd z with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · rw [show (t + t) ^ 2 + (t + t) = 2 * (2 * t ^ 2 + t) by ring]; omega
          · rw [show (2 * t + 1) ^ 2 + (2 * t + 1) = 2 * (2 * t ^ 2 + 3 * t + 1) by ring]; omega
        have hsum_mod : ∑ i, (f i ^ 2 + f i) ≡ ∑ _i : Fin (4 * (q + q)), (0 : ℤ) [ZMOD 2] :=
          Int.ModEq.sum fun i _ => by simp only [Int.ModEq, hz2, Int.zero_emod]
        simpa [Int.ModEq] using hsum_mod
      have hdot : dotProduct v v = ((∑ i, (f i ^ 2 + f i) + 2 * (q : ℤ) : ℤ) : ℝ) := by
        simp only [dotProduct, hf]
        have hterm : ∀ i : Fin (4 * (q + q)),
            ((f i : ℝ) + 1 / 2) * ((f i : ℝ) + 1 / 2) = ((f i ^ 2 + f i : ℤ) : ℝ) + 1 / 4 := by
          intro i; push_cast; ring
        have hs : ∑ i : Fin (4 * (q + q)), ((f i : ℝ) + 1 / 2) * ((f i : ℝ) + 1 / 2) =
            ∑ i : Fin (4 * (q + q)), (((f i ^ 2 + f i : ℤ) : ℝ) + 1 / 4) :=
          Finset.sum_congr rfl fun i _ => hterm i
        rw [hs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        push_cast; ring
      have hev_tot : 2 ∣ (∑ i, (f i ^ 2 + f i) + 2 * (q : ℤ)) := by omega
      rcases hev_tot with ⟨z, hz2⟩
      exact ⟨z, by rw [hdot, hz2]; push_cast; rfl⟩

private lemma dRoots_spec (n : ℕ) :
    (∀ v ∈ dRoots n, dotProduct v v = 2) ∧ (dRoots n).card = 2 * n * (n - 1) := by
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let mkVec (p : Fin n × Fin n) (s1 s2 : Bool) : Fin n → ℝ := fun i =>
    (if i = p.1 then (if s1 then (1 : ℝ) else -1) else 0) +
    (if i = p.2 then (if s2 then (1 : ℝ) else -1) else 0)
  have hd_eq : dRoots n = P.biUnion fun p =>
      {mkVec p true true, mkVec p true false, mkVec p false true, mkVec p false false} := by
    unfold dRoots
    refine Finset.biUnion_congr rfl fun p _ => ?_
    have h1 : (fun i => (if i = p.1 then (1 : ℝ) else 0) + (if i = p.2 then 1 else 0)) = mkVec p true true := rfl
    have h2 : (fun i => (if i = p.1 then (1 : ℝ) else 0) - (if i = p.2 then 1 else 0)) = mkVec p true false := by
      funext i; dsimp [mkVec]; split_ifs <;> ring
    have h3 : (fun i => (if i = p.1 then (-1 : ℝ) else 0) + (if i = p.2 then 1 else 0)) = mkVec p false true := rfl
    have h4 : (fun i => (if i = p.1 then (-1 : ℝ) else 0) - (if i = p.2 then 1 else 0)) = mkVec p false false := by
      funext i; dsimp [mkVec]; split_ifs <;> ring
    rw [h1, h2, h3, h4]
  have hnorm : ∀ p ∈ P, ∀ s1 s2 : Bool, dotProduct (mkVec p s1 s2) (mkVec p s1 s2) = 2 := by
    intro p hp s1 s2
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    have hsq : ∀ b : Bool, (if b then (1 : ℝ) else -1) ^ 2 = 1 := by intro b; cases b <;> norm_num
    simp only [dotProduct, mkVec]
    have hsum : ∑ i : Fin n,
        ((if i = p.1 then if s1 then (1 : ℝ) else -1 else 0) +
         (if i = p.2 then if s2 then (1 : ℝ) else -1 else 0)) *
        ((if i = p.1 then if s1 then (1 : ℝ) else -1 else 0) +
         (if i = p.2 then if s2 then (1 : ℝ) else -1 else 0)) =
        ((if s1 then (1 : ℝ) else -1) ^ 2 + (if s2 then (1 : ℝ) else -1) ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase p.1).erase p.2,
          ((if i = p.1 then if s1 then (1 : ℝ) else -1 else 0) +
           (if i = p.2 then if s2 then (1 : ℝ) else -1 else 0)) *
          ((if i = p.1 then if s1 then (1 : ℝ) else -1 else 0) +
           (if i = p.2 then if s2 then (1 : ℝ) else -1 else 0)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi2 : i ≠ p.2 := (Finset.mem_erase.mp hi).1
          have hi1 : i ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          rw [if_neg hi1, if_neg hi2]; ring
      rw [hrest, add_zero]; cases s1 <;> cases s2 <;> simp [hne, hne.symm, sq]
    rw [hsum, hsq s1, hsq s2]; norm_num
  constructor
  · intro v hv
    rw [hd_eq, Finset.mem_biUnion] at hv
    obtain ⟨p, hp, hv'⟩ := hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with rfl | rfl | rfl | rfl <;> exact hnorm p hp _ _
  · have hmem_pair : ∀ {p q : Fin n × Fin n}, p ∈ P → q ∈ P → ∀ {s1 s2 t1 t2 : Bool},
        mkVec p s1 s2 = mkVec q t1 t2 → p = q ∧ s1 = t1 ∧ s2 = t2 := by
      intro p q hp hq s1 s2 t1 t2 heq
      have hltp : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hltq : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      have hsupp : ∀ (r : Fin n × Fin n) (a b : Bool) (i : Fin n),
          r.1 < r.2 → (mkVec r a b i ≠ 0 ↔ i = r.1 ∨ i = r.2) := by
        intro r a b i hlt
        simp only [mkVec]
        by_cases h1 : i = r.1
        · subst h1; simp [ne_of_lt hlt]; cases a <;> norm_num
        · by_cases h2 : i = r.2
          · subst h2; simp [h1]; cases b <;> norm_num
          · simp [h1, h2]
      have h1 : p.1 = q.1 ∨ p.1 = q.2 := (hsupp q t1 t2 p.1 hltq).mp (by rw [← heq]; exact (hsupp p s1 s2 p.1 hltp).mpr (Or.inl rfl))
      have h2 : p.2 = q.1 ∨ p.2 = q.2 := (hsupp q t1 t2 p.2 hltq).mp (by rw [← heq]; exact (hsupp p s1 s2 p.2 hltp).mpr (Or.inr rfl))
      have hpq : p = q := Prod.ext (by omega) (by omega)
      subst hpq
      have e1 := congrFun heq p.1
      have e2 := congrFun heq p.2
      simp only [mkVec, ↓reduceIte, ne_of_lt hltp, ne_of_gt hltp, add_zero, zero_add] at e1 e2
      have hs1 : s1 = t1 := by cases s1 <;> cases t1 <;> (try rfl) <;> norm_num at e1
      have hs2 : s2 = t2 := by cases s2 <;> cases t2 <;> (try rfl) <;> norm_num at e2
      exact ⟨rfl, hs1, hs2⟩
    rw [hd_eq, Finset.card_biUnion]
    · have h4 : ∀ p ∈ P, ({mkVec p true true, mkVec p true false, mkVec p false true, mkVec p false false} : Finset _).card = 4 := by
        intro p hp
        have hne : ∀ s1 s2 t1 t2 : Bool, (s1 ≠ t1 ∨ s2 ≠ t2) → mkVec p s1 s2 ≠ mkVec p t1 t2 := by
          intro s1 s2 t1 t2 h e
          obtain ⟨_, h1, h2⟩ := hmem_pair hp hp e
          rcases h with h | h <;> contradiction
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]; exact hne false true false false (Or.inr (by decide))
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne true false false true (Or.inl (by decide)), hne true false false false (Or.inl (by decide))⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne true true true false (Or.inr (by decide)), hne true true false true (Or.inl (by decide)),
            hne true true false false (Or.inl (by decide))⟩
      rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul]
      have hPcard : P.card = n * (n - 1) / 2 := by
        rw [show P.card = ((Finset.univ : Finset (Fin n)).powersetCard 2).card by
          apply Finset.card_bij (fun p _ => {p.1, p.2})
          · intro p hp; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hp).2)⟩
          · intro p hp q hq heq
            have ha : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := heq ▸ by simp
            have hb : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := heq ▸ by simp
            have hp' := (Finset.mem_filter.mp hp).2
            have hq' := (Finset.mem_filter.mp hq).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            exact Prod.ext (by omega) (by omega)
          · intro s hs
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
            · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩]
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
      rw [hPcard]
      have hev : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (2 * k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by simp; ring⟩
      rcases hev with ⟨q, hq⟩
      rw [hq, Nat.mul_div_cancel_left _ (by norm_num), mul_assoc, hq]; ring
    · intro p hp q hq hpq
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl | rfl | rfl <;> rcases hv2 with h | h | h | h <;>
        exact hpq (hmem_pair hp hq h).1

private lemma dRoots_mem_gammaLat (k : ℕ) (v : Fin (4 * k) → ℝ) (hv : v ∈ dRoots (4 * k)) :
    v ∈ gammaLat k := by
  unfold dRoots at hv
  rw [Finset.mem_biUnion] at hv
  obtain ⟨p, _, hv'⟩ := hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
  rcases hv' with rfl | rfl | rfl | rfl
  · refine ⟨Or.inl fun i => ⟨(if i = p.1 then 1 else 0) + (if i = p.2 then 1 else 0), by push_cast; split_ifs <;> norm_num⟩,
      ⟨1, by rw [Finset.sum_add_distrib]; simp; norm_num⟩⟩
  · refine ⟨Or.inl fun i => ⟨(if i = p.1 then 1 else 0) - (if i = p.2 then 1 else 0), by push_cast; split_ifs <;> norm_num⟩,
      ⟨0, by rw [Finset.sum_sub_distrib]; simp⟩⟩
  · refine ⟨Or.inl fun i => ⟨(if i = p.1 then -1 else 0) + (if i = p.2 then 1 else 0), by push_cast; split_ifs <;> norm_num⟩,
      ⟨0, by rw [Finset.sum_add_distrib]; simp⟩⟩
  · refine ⟨Or.inl fun i => ⟨(if i = p.1 then -1 else 0) - (if i = p.2 then 1 else 0), by push_cast; split_ifs <;> norm_num⟩,
      ⟨-1, by rw [Finset.sum_sub_distrib]; simp; norm_num⟩⟩

end OMA.P_mo_374364

open OMA.P_mo_374364 OMA.S_mo_374364 in
theorem OMA.solution : type_of% @OMA.S_mo_374364.main := by
  refine ⟨?_, gammaLat_even_iff, ?_, dRoots_spec, ?_, ?_, ?_, ⟨by norm_num, by norm_num⟩⟩
  · intro k
    refine ⟨⟨Or.inl fun _ => ⟨0, by simp⟩, ⟨0, by simp⟩⟩, ?_, ?_, ?_⟩
    · rintro u ⟨hu, ⟨mu, hmu⟩⟩ v ⟨hv, ⟨mv, hmv⟩⟩
      refine ⟨?_, ⟨mu + mv, by
        simp only [Pi.add_apply, Finset.sum_add_distrib, hmu, hmv]; push_cast; ring⟩⟩
      rcases hu with hzu | hhu <;> rcases hv with hzv | hhv
      · left; intro i; obtain ⟨a, ha⟩ := hzu i; obtain ⟨b, hb⟩ := hzv i
        exact ⟨a + b, by simp [ha, hb]⟩
      · right; intro i; obtain ⟨a, ha⟩ := hzu i; obtain ⟨b, hb⟩ := hhv i
        exact ⟨a + b, by simp [ha, hb]; ring⟩
      · right; intro i; obtain ⟨a, ha⟩ := hhu i; obtain ⟨b, hb⟩ := hzv i
        exact ⟨a + b, by simp [ha, hb]; ring⟩
      · left; intro i; obtain ⟨a, ha⟩ := hhu i; obtain ⟨b, hb⟩ := hhv i
        exact ⟨a + b + 1, by simp [ha, hb]; push_cast; ring⟩
    · rintro v ⟨hv, ⟨m, hm⟩⟩
      refine ⟨?_, ⟨-m, by simp only [Pi.neg_apply, Finset.sum_neg_distrib, hm]; push_cast; ring⟩⟩
      rcases hv with hz | hh
      · left; intro i; obtain ⟨a, ha⟩ := hz i; exact ⟨-a, by simp [ha]⟩
      · right; intro i; obtain ⟨a, ha⟩ := hh i; exact ⟨-a - 1, by simp [ha]; push_cast; ring⟩
    · rintro u ⟨hu, ⟨mu, hmu⟩⟩ v ⟨hv, ⟨mv, hmv⟩⟩
      rcases hu with hzu | hhu <;> rcases hv with hzv | hhv
      · choose f hf using hzu; choose g hg using hzv
        exact ⟨∑ i, f i * g i, by simp only [dotProduct, hf, hg]; push_cast; rfl⟩
      · choose f hf using hzu; choose g hg using hhv
        refine ⟨∑ i, f i * g i + mu, ?_⟩
        simp only [dotProduct, hf, hg, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        have hfsum : ∑ i, (f i : ℝ) = 2 * mu := by simpa [← hf] using hmu
        rw [hfsum]; push_cast; ring
      · choose f hf using hhu; choose g hg using hzv
        refine ⟨∑ i, f i * g i + mv, ?_⟩
        simp only [dotProduct, hf, hg, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hgsum : ∑ i, (g i : ℝ) = 2 * mv := by simpa [← hg] using hmv
        rw [hgsum]; push_cast; ring
      · choose f hf using hhu; choose g hg using hhv
        have hfsum : ∑ i, f i + 2 * (k : ℤ) = 2 * mu := by
          have hcast : ((∑ i, f i + 2 * (k : ℤ) : ℤ) : ℝ) = ((2 * mu : ℤ) : ℝ) := by
            have hs := sum_z_plus_half k f
            have hv : ∑ i, ((f i : ℝ) + 1 / 2) = ∑ i, u i := Finset.sum_congr rfl fun i _ => (hf i).symm
            rw [hv, hmu] at hs
            push_cast at hs ⊢; linarith
          exact_mod_cast hcast
        have hgsum : ∑ i, g i + 2 * (k : ℤ) = 2 * mv := by
          have hcast : ((∑ i, g i + 2 * (k : ℤ) : ℤ) : ℝ) = ((2 * mv : ℤ) : ℝ) := by
            have hs := sum_z_plus_half k g
            have hv : ∑ i, ((g i : ℝ) + 1 / 2) = ∑ i, v i := Finset.sum_congr rfl fun i _ => (hg i).symm
            rw [hv, hmv] at hs
            push_cast at hs ⊢; linarith
          exact_mod_cast hcast
        refine ⟨∑ i, f i * g i + (mu + mv - k), ?_⟩
        simp only [dotProduct, hf, hg]
        have hterm : ∀ i : Fin (4 * k),
            ((f i : ℝ) + 1 / 2) * ((g i : ℝ) + 1 / 2) =
            (f i : ℝ) * (g i : ℝ) + (1 / 2) * ((f i : ℝ) + (g i : ℝ)) + 1 / 4 := by
          intro i; ring
        simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        have hfr : ∑ i, (f i : ℝ) = 2 * mu - 2 * k := by
          have : ((∑ i, f i : ℤ) : ℝ) = ((2 * mu - 2 * k : ℤ) : ℝ) := by
            exact_mod_cast (by omega : ∑ i, f i = 2 * mu - 2 * k)
          push_cast at this; exact this
        have hgr : ∑ i, (g i : ℝ) = 2 * mv - 2 * k := by
          have : ((∑ i, g i : ℤ) : ℝ) = ((2 * mv - 2 * k : ℤ) : ℝ) := by
            exact_mod_cast (by omega : ∑ i, g i = 2 * mv - 2 * k)
          push_cast at this; exact this
        rw [hfr, hgr]; push_cast; ring
  · intro k; constructor
    · rintro ⟨q, rfl⟩; exact ⟨q, by ring⟩
    · rintro ⟨q, hq⟩; exact ⟨q, by omega⟩
  · exact dRoots_mem_gammaLat
  · rintro L hL ⟨e, hmem, hiso⟩
    let v : Fin 24 → ℝ := fun i => if i = 0 ∨ i = 1 then 1 else 0
    have hvG : v ∈ gammaLat 6 := by
      refine ⟨Or.inl fun i => ⟨if i = 0 ∨ i = 1 then 1 else 0, by dsimp [v]; split_ifs <;> norm_num⟩,
        ⟨1, ?_⟩⟩
      dsimp only [v]
      have h01 : (0 : Fin 24) ≠ 1 := by decide
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 24)),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (1 : Fin 24)⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase (0 : Fin 24)).erase 1, (if x = 0 ∨ x = 1 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have h1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
          have h0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [h0, h1]
      rw [hrest]; norm_num
    have hv2 : dotProduct v v = 2 := by
      simp only [dotProduct, v]
      have h01 : (0 : Fin 24) ≠ 1 := by decide
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 24)),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ (1 : Fin 24)⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase (0 : Fin 24)).erase 1,
          (if x = 0 ∨ x = 1 then (1 : ℝ) else 0) * (if x = 0 ∨ x = 1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have h1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
          have h0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [h0, h1]
      rw [hrest]; norm_num
    exact hL (e v) ((hmem v).mpr hvG) ((hiso v v).trans hv2)
  · intro m hm
    constructor
    · rintro ⟨h1, h2⟩
      have hev1 : Even m := by
        by_contra hodd
        rcases Nat.even_or_odd m with h | ⟨t, rfl⟩
        · exact hodd h
        · rw [pow_add, pow_mul] at h1; norm_num at h1
      rcases hev1 with ⟨k, rfl⟩
      have hk : (k + k) / 2 = k := by omega
      rw [hk] at h2
      have hev2 : Even k := by
        by_contra hodd
        rcases Nat.even_or_odd k with h | ⟨t, rfl⟩
        · exact hodd h
        · rw [pow_add, pow_mul] at h2; norm_num at h2
      rcases hev2 with ⟨q, rfl⟩
      exact ⟨q, by omega⟩
    · rintro ⟨q, rfl⟩
      exact ⟨by rw [show 4 * q = 2 * (2 * q) by ring, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow],
        by rw [show 4 * q / 2 = 2 * q by omega, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow]⟩
