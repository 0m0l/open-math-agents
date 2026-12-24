import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of Erdos19.erdos_19.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: every STS(21) (3-uniform linear hypergraph on Fin 21 with 70 triples)
contains a 6-matching, verified from the exported kernel certificates.
-/

namespace E19N21STS21
open Finset
open scoped Classical

-- Section 2: Abstract T1 (Type a + Type b), C4 bound, fractional clique cover, and capTable soundness

private lemma edgesOfColorGo_mem (cm k es : ℕ) (acc : List (ℕ × ℕ)) (a b : ℕ) :
    (a, b) ∈ M.edgesOfColorGo cm k es acc ↔
      (a, b) ∈ acc ∨ ∃ j < k, M.bitSet cm ((es / 16 ^ j) % 16) = true ∧ a = M.edgeU ((es / 16 ^ j) % 16) ∧ b = M.edgeV ((es / 16 ^ j) % 16) := by
  induction k generalizing es acc with
  | zero => simp [M.edgesOfColorGo]
  | succ k ih =>
    unfold M.edgesOfColorGo; simp only [nat_div_eq, nat_mod_eq]
    have hshift : ∀ j', ((es / 16) / 16 ^ j') % 16 = (es / 16 ^ (j' + 1)) % 16 := fun j' => by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul, mul_comm]
    by_cases hb : M.bitSet cm (es % 16) = true
    · simp only [hb, ite_true, ih, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ((⟨rfl, rfl⟩ | ha) | ⟨j', hj', hbj, rfl, rfl⟩)
        · right; exact ⟨0, Nat.succ_pos k, by simpa using hb, by simp, by simp⟩
        · exact Or.inl ha
        · right; exact ⟨j' + 1, by omega, by rwa [← hshift j'], by rw [← hshift j'], by rw [← hshift j']⟩
      · rintro (ha | ⟨j, hj, hbj, rfl, rfl⟩)
        · exact Or.inl (Or.inr ha)
        · cases j with
          | zero => exact Or.inl (Or.inl ⟨by simp, by simp⟩)
          | succ j' => right; exact ⟨j', by omega, by rwa [hshift j'], by rw [hshift j'], by rw [hshift j']⟩
    · have hbf := bool_eq_false_of_not_eq_true hb
      simp only [hbf, Bool.false_eq_true, ite_false, ih]
      constructor
      · rintro (ha | ⟨j', hj', hbj, rfl, rfl⟩)
        · exact Or.inl ha
        · right; exact ⟨j' + 1, by omega, by rwa [← hshift j'], by rw [← hshift j'], by rw [← hshift j']⟩
      · rintro (ha | ⟨j, hj, hbj, rfl, rfl⟩)
        · exact Or.inl ha
        · cases j with
          | zero => simp [hbf] at hbj
          | succ j' => right; exact ⟨j', by omega, by rwa [hshift j'], by rw [hshift j'], by rw [hshift j']⟩

private lemma disj_add_of_disj {a b c : ℕ}
    (hab : ∀ x, !(M.bitSet a x && M.bitSet b x) = true)
    (hac : ∀ x, !(M.bitSet a x && M.bitSet c x) = true)
    (hbc : ∀ x, !(M.bitSet b x && M.bitSet c x) = true) :
    ∀ x, !(M.bitSet (a + b) x && M.bitSet c x) = true := fun x => by
  rw [bitSet_add_disj hab x]
  have h1 := hac x; have h2 := hbc x
  cases ba : M.bitSet a x <;> cases bb : M.bitSet b x <;> cases bc : M.bitSet c x <;>
  simp_all

private lemma valid_color_subset {m : ℕ} (hm : M.isValidMask m = true) (c : Fin 3) {e : ℕ}
    (hb : M.bitSet (M.colorMask (M.getInfoPacked (M.maskToId m)) c.1) e = true) :
    e < 15 ∧ M.bitSet m e = true := by
  obtain ⟨_, hsum, hd01, hd02, hd12, _, _, _, _, _, _, _⟩ := validInfo_fields hm
  set p := M.getInfoPacked (M.maskToId m)
  have hm_lt : m < 32768 := lt_32768_of_isValidMask hm
  have hc0_lt : M.infC0 p < 32768 := by omega
  have hc1_lt : M.infC1 p < 32768 := by omega
  have hc2_lt : M.infC2 p < 32768 := by omega
  have hd01a := (masksDisj15_iff_all hc0_lt).mp hd01
  have hd02a := (masksDisj15_iff_all hc0_lt).mp hd02
  have hd12a := (masksDisj15_iff_all hc1_lt).mp hd12
  have hd012 := disj_add_of_disj hd01a hd02a hd12a
  have hbm : M.bitSet m e = (M.bitSet (M.infC0 p) e || M.bitSet (M.infC1 p) e || M.bitSet (M.infC2 p) e) := by
    rw [← hsum, bitSet_add_disj hd012 e, bitSet_add_disj hd01a e]
  have hlt15 : e < 15 := by
    by_contra hge
    have hc_lt : M.colorMask p c.1 < 2 ^ 15 := by fin_cases c <;> dsimp [M.colorMask] <;> omega
    have := bitSet_false_of_lt_two_pow (k := 15) hc_lt (by omega : 15 ≤ e)
    rw [this] at hb; contradiction
  refine ⟨hlt15, ?_⟩
  rw [hbm]; fin_cases c <;> simp [M.colorMask] at hb <;> simp [hb]

private lemma valid_color_disj {m : ℕ} (hm : M.isValidMask m = true) {c1 c2 : Fin 3} (hne : c1 ≠ c2) (e : ℕ) :
    !(M.bitSet (M.colorMask (M.getInfoPacked (M.maskToId m)) c1.1) e &&
      M.bitSet (M.colorMask (M.getInfoPacked (M.maskToId m)) c2.1) e) = true := by
  obtain ⟨_, hsum, hd01, hd02, hd12, _, _, _, _, _, _, _⟩ := validInfo_fields hm
  set p := M.getInfoPacked (M.maskToId m)
  have hm_lt : m < 32768 := lt_32768_of_isValidMask hm
  have hd01a := (masksDisj15_iff_all (by omega : M.infC0 p < 32768)).mp hd01 e
  have hd02a := (masksDisj15_iff_all (by omega : M.infC0 p < 32768)).mp hd02 e
  have hd12a := (masksDisj15_iff_all (by omega : M.infC1 p < 32768)).mp hd12 e
  fin_cases c1 <;> fin_cases c2 <;> simp_all [M.colorMask, Bool.and_comm]

private lemma valid_color_partition {m : ℕ} (hm : M.isValidMask m = true) {e : ℕ} (hbe : M.bitSet m e = true) :
    ∃ c : Fin 3, M.bitSet (M.colorMask (M.getInfoPacked (M.maskToId m)) c.1) e = true := by
  obtain ⟨_, hsum, hd01, hd02, hd12, _, _, _, _, _, _, _⟩ := validInfo_fields hm
  set p := M.getInfoPacked (M.maskToId m)
  have hm_lt : m < 32768 := lt_32768_of_isValidMask hm
  have hd01a := (masksDisj15_iff_all (by omega : M.infC0 p < 32768)).mp hd01
  have hd02a := (masksDisj15_iff_all (by omega : M.infC0 p < 32768)).mp hd02
  have hd12a := (masksDisj15_iff_all (by omega : M.infC1 p < 32768)).mp hd12
  have hd012 := disj_add_of_disj hd01a hd02a hd12a
  rw [← hsum, bitSet_add_disj hd012 e, bitSet_add_disj hd01a e] at hbe
  rcases Bool.or_eq_true _ _ |>.mp hbe with h01 | h2
  · rcases Bool.or_eq_true _ _ |>.mp h01 with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  · exact ⟨2, h2⟩

private lemma edgesOfColor_mem {m : ℕ} (hm : M.isValidMask m = true) (c : Fin 3) (a b : ℕ) :
    (a, b) ∈ M.edgesOfColor (M.getInfoPacked (M.maskToId m)) c.1 ↔
      ∃ e : Fin 15, M.bitSet (M.colorMask (M.getInfoPacked (M.maskToId m)) c.1) e.1 = true ∧ a = M.edgeU e.1 ∧ b = M.edgeV e.1 := by
  obtain ⟨_, _, _, _, _, _, hes, _, _, _, _, _⟩ := validInfo_fields hm
  obtain ⟨h1, _, _, h4⟩ := esMatchesMaskGo_edges m _ _ 0 hes
  unfold M.edgesOfColor
  rw [edgesOfColorGo_mem]; simp only [List.not_mem_nil, false_or]
  constructor
  · rintro ⟨j, hj, hbc, rfl, rfl⟩
    exact ⟨⟨_, h1 j hj⟩, hbc, rfl, rfl⟩
  · rintro ⟨e, hbc, rfl, rfl⟩
    have hbm := (valid_color_subset hm c hbc).2
    rw [h4 e.1, bitSet_zero, Bool.false_or, decide_eq_true_iff] at hbm
    obtain ⟨j, hj, heq⟩ := hbm
    exact ⟨j, hj, by rwa [heq], by rw [heq], by rw [heq]⟩

private lemma usesUInList_iff (u : ℕ) (L : List (ℕ × ℕ)) :
    M.usesUInList u L = true ↔ ∃ p ∈ L, p.1 = u ∨ p.2 = u := by
  induction L with
  | nil => simp [M.usesUInList]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    unfold M.usesUInList
    by_cases hc : (Nat.beq a u || Nat.beq b u) = true
    · simp only [hc, ite_true, true_iff]
      simp only [Bool.or_eq_true, nat_beq_eq_decide, decide_eq_true_eq] at hc
      exact ⟨(a, b), List.mem_cons_self .., hc⟩
    · have hcf := bool_eq_false_of_not_eq_true hc
      simp only [hcf, Bool.false_eq_true, ite_false, ih, List.mem_cons]
      simp only [Bool.or_eq_false_iff, nat_beq_eq_decide, decide_eq_false_iff_not] at hcf
      constructor
      · rintro ⟨p, hp, hu⟩; exact ⟨p, Or.inr hp, hu⟩
      · rintro ⟨p, rfl | hp, hu⟩
        · simp [hcf.1, hcf.2] at hu
        · exact ⟨p, hp, hu⟩

private lemma filterAvoidU_mem (u : ℕ) (L : List (ℕ × ℕ)) (a b : ℕ) :
    (a, b) ∈ M.filterAvoidU u L ↔ (a, b) ∈ L ∧ a ≠ u ∧ b ≠ u := by
  induction L with
  | nil => simp [M.filterAvoidU]
  | cons hd tl ih =>
    rcases hd with ⟨x, y⟩
    unfold M.filterAvoidU
    by_cases hc : (Nat.beq x u || Nat.beq y u) = true
    · simp only [hc, ite_true, ih, List.mem_cons, Prod.mk.injEq]
      simp only [Bool.or_eq_true, nat_beq_eq_decide, decide_eq_true_eq] at hc
      constructor
      · rintro ⟨hmem, h1, h2⟩; exact ⟨Or.inr hmem, h1, h2⟩
      · rintro ⟨⟨rfl, rfl⟩ | hmem, h1, h2⟩
        · omega
        · exact ⟨hmem, h1, h2⟩
    · have hcf := bool_eq_false_of_not_eq_true hc
      simp only [hcf, Bool.false_eq_true, ite_false, List.mem_cons, Prod.mk.injEq, ih]
      simp only [Bool.or_eq_false_iff, nat_beq_eq_decide, decide_eq_false_iff_not] at hcf
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hmem, h1, h2⟩)
        · exact ⟨Or.inl ⟨rfl, rfl⟩, hcf.1, hcf.2⟩
        · exact ⟨Or.inr hmem, h1, h2⟩
      · rintro ⟨⟨rfl, rfl⟩ | hmem, h1, h2⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hmem, h1, h2⟩

private lemma usesVertPacked_iff {m : ℕ} (hm : M.isValidMask m = true) (c : Fin 3) (u : ℕ) :
    M.usesVertPacked (M.colorMask (M.getInfoPacked (M.maskToId m)) c.1) u (M.infSz (M.getInfoPacked (M.maskToId m)))
      (M.infEs (M.getInfoPacked (M.maskToId m))) = true ↔
      ∃ e : Fin 15, M.bitSet (M.colorMask (M.getInfoPacked (M.maskToId m)) c.1) e.1 = true ∧ (M.edgeU e.1 = u ∨ M.edgeV e.1 = u) := by
  have aux : ∀ cm k es, M.usesVertPacked cm u k es = true ↔
      ∃ j < k, M.bitSet cm ((es / 16 ^ j) % 16) = true ∧ (M.edgeU ((es / 16 ^ j) % 16) = u ∨ M.edgeV ((es / 16 ^ j) % 16) = u) := by
    intro cm k
    induction k with
    | zero => intro es; simp [M.usesVertPacked]
    | succ k ih =>
      intro es; unfold M.usesVertPacked; simp only [nat_div_eq, nat_mod_eq]
      have hshift : ∀ j', ((es / 16) / 16 ^ j') % 16 = (es / 16 ^ (j' + 1)) % 16 := fun j' => by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul, mul_comm]
      by_cases hc : (M.bitSet cm (es % 16) && (Nat.beq (M.edgeU (es % 16)) u || Nat.beq (M.edgeV (es % 16)) u)) = true
      · simp only [hc, ite_true, true_iff]
        simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_eq_decide, decide_eq_true_eq] at hc
        exact ⟨0, Nat.succ_pos k, by simpa using hc.1, by simpa using hc.2⟩
      · have hcf := bool_eq_false_of_not_eq_true hc
        simp only [hcf, Bool.false_eq_true, ite_false, ih]
        constructor
        · rintro ⟨j', hj', h1, h2⟩; exact ⟨j' + 1, by omega, by rwa [← hshift j'], by rwa [← hshift j']⟩
        · rintro ⟨j, hj, h1, h2⟩
          cases j with
          | zero =>
            simp only [pow_zero, Nat.div_one] at h1 h2
            have : (M.bitSet cm (es % 16) && (Nat.beq (M.edgeU (es % 16)) u || Nat.beq (M.edgeV (es % 16)) u)) = true := by
              simp [h1, nat_beq_eq_decide, h2]
            rw [this] at hcf; contradiction
          | succ j' => exact ⟨j', by omega, by rwa [hshift j'], by rwa [hshift j']⟩
  obtain ⟨_, _, _, _, _, _, hes, _, _, _, _, _⟩ := validInfo_fields hm
  obtain ⟨h1, _, _, h4⟩ := esMatchesMaskGo_edges m _ _ 0 hes
  rw [aux]
  constructor
  · rintro ⟨j, hj, hbc, huv⟩; exact ⟨⟨_, h1 j hj⟩, hbc, huv⟩
  · rintro ⟨e, hbc, huv⟩
    have hbm := (valid_color_subset hm c hbc).2
    rw [h4 e.1, bitSet_zero, Bool.false_or, decide_eq_true_iff] at hbm
    obtain ⟨j, hj, heq⟩ := hbm
    exact ⟨j, hj, by rwa [heq], by rwa [heq]⟩

private lemma usesUInList_edgesOfColor_iff {m : ℕ} (hm : M.isValidMask m = true) (c : Fin 3) (u : ℕ) :
    M.usesUInList u (M.edgesOfColor (M.getInfoPacked (M.maskToId m)) c.1) = true ↔
      ∃ e : Fin 15, M.bitSet (M.colorMask (M.getInfoPacked (M.maskToId m)) c.1) e.1 = true ∧ (M.edgeU e.1 = u ∨ M.edgeV e.1 = u) := by
  rw [usesUInList_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, huv⟩
    obtain ⟨e, hbe, rfl, rfl⟩ := (edgesOfColor_mem hm c a b).mp hmem
    exact ⟨e, hbe, huv⟩
  · rintro ⟨e, hbe, huv⟩
    exact ⟨(M.edgeU e.1, M.edgeV e.1), (edgesOfColor_mem hm c _ _).mpr ⟨e, hbe, rfl, rfl⟩, huv⟩

private lemma otherEdgesAvoidU_mem {m : ℕ} (hm : M.isValidMask m = true) (c : Fin 3) (u a b : ℕ) :
    (a, b) ∈ M.otherEdgesAvoidU (M.getInfoPacked (M.maskToId m)) c.1 u ↔
      ∃ c' : Fin 3, c' ≠ c ∧ ∃ e : Fin 15, M.bitSet (M.colorMask (M.getInfoPacked (M.maskToId m)) c'.1) e.1 = true ∧
        a = M.edgeU e.1 ∧ b = M.edgeV e.1 ∧ a ≠ u ∧ b ≠ u := by
  have aux : ∀ cm k es acc, (a, b) ∈ M.otherEdgesAvoidUGo cm u k es acc ↔
      (a, b) ∈ acc ∨ ∃ j < k, M.bitSet cm ((es / 16 ^ j) % 16) = false ∧
        a = M.edgeU ((es / 16 ^ j) % 16) ∧ b = M.edgeV ((es / 16 ^ j) % 16) ∧ a ≠ u ∧ b ≠ u := by
    intro cm k
    induction k with
    | zero => intro _ acc; simp [M.otherEdgesAvoidUGo]
    | succ k ih =>
      intro es acc; unfold M.otherEdgesAvoidUGo; simp only [nat_div_eq, nat_mod_eq]
      have hshift : ∀ j', ((es / 16) / 16 ^ j') % 16 = (es / 16 ^ (j' + 1)) % 16 := fun j' => by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul, mul_comm]
      by_cases hbc : M.bitSet cm (es % 16) = true
      · simp only [hbc, ite_true, ih]
        constructor
        · rintro (ha | ⟨j', hj', h1, h2, h3, h4, h5⟩)
          · exact Or.inl ha
          · right; exact ⟨j' + 1, by omega, by rwa [← hshift j'], by rwa [← hshift j'], by rwa [← hshift j'], h4, h5⟩
        · rintro (ha | ⟨j, hj, h1, h2, h3, h4, h5⟩)
          · exact Or.inl ha
          · cases j with
            | zero => simp [hbc] at h1
            | succ j' => right; exact ⟨j', by omega, by rwa [hshift j'], by rwa [hshift j'], by rwa [hshift j'], h4, h5⟩
      · have hbcf := bool_eq_false_of_not_eq_true hbc
        simp only [hbcf, Bool.false_eq_true, ite_false]
        by_cases hu : (Nat.beq (M.edgeU (es % 16)) u || Nat.beq (M.edgeV (es % 16)) u) = true
        · simp only [hu, ite_true, ih]
          simp only [Bool.or_eq_true, nat_beq_eq_decide, decide_eq_true_eq] at hu
          constructor
          · rintro (ha | ⟨j', hj', h1, h2, h3, h4, h5⟩)
            · exact Or.inl ha
            · right; exact ⟨j' + 1, by omega, by rwa [← hshift j'], by rwa [← hshift j'], by rwa [← hshift j'], h4, h5⟩
          · rintro (ha | ⟨j, hj, h1, h2, h3, h4, h5⟩)
            · exact Or.inl ha
            · cases j with
              | zero => simp only [pow_zero, Nat.div_one] at h2 h3; omega
              | succ j' => right; exact ⟨j', by omega, by rwa [hshift j'], by rwa [hshift j'], by rwa [hshift j'], h4, h5⟩
        · have huf := bool_eq_false_of_not_eq_true hu
          simp only [huf, Bool.false_eq_true, ite_false, ih, List.mem_cons, Prod.mk.injEq]
          simp only [Bool.or_eq_false_iff, nat_beq_eq_decide, decide_eq_false_iff_not] at huf
          constructor
          · rintro ((⟨rfl, rfl⟩ | ha) | ⟨j', hj', h1, h2, h3, h4, h5⟩)
            · right; exact ⟨0, Nat.succ_pos k, by simpa using hbcf, by simp, by simp, huf.1, huf.2⟩
            · exact Or.inl ha
            · right; exact ⟨j' + 1, by omega, by rwa [← hshift j'], by rwa [← hshift j'], by rwa [← hshift j'], h4, h5⟩
          · rintro (ha | ⟨j, hj, h1, h2, h3, h4, h5⟩)
            · exact Or.inl (Or.inr ha)
            · cases j with
              | zero => exact Or.inl (Or.inl ⟨by simpa using h2, by simpa using h3⟩)
              | succ j' => right; exact ⟨j', by omega, by rwa [hshift j'], by rwa [hshift j'], by rwa [hshift j'], h4, h5⟩
  obtain ⟨_, _, _, _, _, _, hes, _, _, _, _, _⟩ := validInfo_fields hm
  obtain ⟨h1, _, _, h4⟩ := esMatchesMaskGo_edges m _ _ 0 hes
  unfold M.otherEdgesAvoidU; rw [aux]; simp only [List.not_mem_nil, false_or]
  constructor
  · rintro ⟨j, hj, hbf, rfl, rfl, hne1, hne2⟩
    have hbm : M.bitSet m ((M.infEs (M.getInfoPacked (M.maskToId m)) / 16 ^ j) % 16) = true := by
      rw [h4, bitSet_zero, Bool.false_or, decide_eq_true_iff]; exact ⟨j, hj, rfl⟩
    obtain ⟨c', hbc'⟩ := valid_color_partition hm hbm
    have hne : c' ≠ c := fun h => by subst h; rw [hbf] at hbc'; contradiction
    exact ⟨c', hne, ⟨_, h1 j hj⟩, hbc', rfl, rfl, hne1, hne2⟩
  · rintro ⟨c', hne, e, hbc', rfl, rfl, hne1, hne2⟩
    have hbm := (valid_color_subset hm c' hbc').2
    rw [h4 e.1, bitSet_zero, Bool.false_or, decide_eq_true_iff] at hbm
    obtain ⟨j, hj, heq⟩ := hbm
    have hdisj := valid_color_disj hm hne e.1
    rw [hbc', Bool.true_and] at hdisj
    have hbf : M.bitSet (M.colorMask (M.getInfoPacked (M.maskToId m)) c.1) e.1 = false := by simpa using hdisj
    exact ⟨j, hj, by rwa [heq], by rw [heq], by rw [heq], hne1, hne2⟩

private lemma anyDisjPairs_iff (l1 l2 : List (ℕ × ℕ)) :
    M.anyDisjPairs l1 l2 = true ↔
      ∃ p1 ∈ l1, ∃ p2 ∈ l2, p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2 := by
  unfold M.anyDisjPairs
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_decide, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨a1, b1⟩, h1, ⟨a2, b2⟩, h2, ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩⟩; exact ⟨(a1, b1), h1, (a2, b2), h2, x1, x2, x3, x4⟩
  · rintro ⟨⟨a1, b1⟩, h1, ⟨a2, b2⟩, h2, x1, x2, x3, x4⟩; exact ⟨(a1, b1), h1, (a2, b2), h2, ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩⟩

private lemma avAt_eq_card {m : ℕ} (hm : M.isValidMask m = true) (u : Fin 6) :
    M.avAt (M.infAv (M.getInfoPacked (M.maskToId m))) u.1 =
      ((univ : Finset (Fin 3)).filter fun c =>
        ¬ (∃ e : Fin 15, M.bitSet (M.colorMask (M.getInfoPacked (M.maskToId m)) c.1) e.1 = true ∧
          (M.edgeU e.1 = u.1 ∨ M.edgeV e.1 = u.1))).card := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hav⟩ := validInfo_fields hm
  set p := M.getInfoPacked (M.maskToId m)
  have aux : ∀ k, M.avMatchesGo p k = true → ∀ v < k,
      M.avAt (M.infAv p) v =
        (if M.usesVertPacked (M.infC0 p) v (M.infSz p) (M.infEs p) then 0 else 1) +
        (if M.usesVertPacked (M.infC1 p) v (M.infSz p) (M.infEs p) then 0 else 1) +
        (if M.usesVertPacked (M.infC2 p) v (M.infSz p) (M.infEs p) then 0 else 1) := by
    intro k
    induction k with
    | zero => intro _ _ hv; omega
    | succ k ih =>
      unfold M.avMatchesGo
      intro h v hv
      by_cases hc : Nat.beq (M.avAt (M.infAv p) k)
          ((if M.usesVertPacked (M.infC0 p) k (M.infSz p) (M.infEs p) then 0 else 1) +
           (if M.usesVertPacked (M.infC1 p) k (M.infSz p) (M.infEs p) then 0 else 1) +
           (if M.usesVertPacked (M.infC2 p) k (M.infSz p) (M.infEs p) then 0 else 1)) = true
      · simp only [hc, ite_true] at h
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
        · exact ih h v hlt
        · exact Nat.eq_of_beq_eq_true hc
      · have hcf := bool_eq_false_of_not_eq_true hc
        simp [hcf] at h
  rw [aux 6 hav u.1 u.2]
  have hsum : ((univ : Finset (Fin 3)).filter fun c =>
      ¬ (∃ e : Fin 15, M.bitSet (M.colorMask p c.1) e.1 = true ∧ (M.edgeU e.1 = u.1 ∨ M.edgeV e.1 = u.1))).card =
      ∑ c : Fin 3, if ¬ (∃ e : Fin 15, M.bitSet (M.colorMask p c.1) e.1 = true ∧ (M.edgeU e.1 = u.1 ∨ M.edgeV e.1 = u.1)) then 1 else 0 := by
    rw [card_filter]
  rw [hsum, Fin.sum_univ_three]
  have h0 : (M.usesVertPacked (M.infC0 p) u.1 (M.infSz p) (M.infEs p) = true) ↔
      ∃ e : Fin 15, M.bitSet (M.colorMask p 0) e.1 = true ∧ (M.edgeU e.1 = u.1 ∨ M.edgeV e.1 = u.1) :=
    usesVertPacked_iff hm 0 u.1
  have h1 : (M.usesVertPacked (M.infC1 p) u.1 (M.infSz p) (M.infEs p) = true) ↔
      ∃ e : Fin 15, M.bitSet (M.colorMask p 1) e.1 = true ∧ (M.edgeU e.1 = u.1 ∨ M.edgeV e.1 = u.1) :=
    usesVertPacked_iff hm 1 u.1
  have h2 : (M.usesVertPacked (M.infC2 p) u.1 (M.infSz p) (M.infEs p) = true) ↔
      ∃ e : Fin 15, M.bitSet (M.colorMask p 2) e.1 = true ∧ (M.edgeU e.1 = u.1 ∨ M.edgeV e.1 = u.1) :=
    usesVertPacked_iff hm 2 u.1
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  by_cases b0 : M.usesVertPacked (M.infC0 p) u.1 (M.infSz p) (M.infEs p) = true <;>
  by_cases b1 : M.usesVertPacked (M.infC1 p) u.1 (M.infSz p) (M.infEs p) = true <;>
  by_cases b2 : M.usesVertPacked (M.infC2 p) u.1 (M.infSz p) (M.infEs p) = true <;>
  simp [b0, b1, b2, ← h0, ← h1, ← h2]

-- Abstract T1Allowed and T1Valid
private def T1Allowed (m1 m2 : ℕ) (u : Fin 6) (ci cj : Fin 3) : Prop :=
  let p1 := M.getInfoPacked (M.maskToId m1)
  let p2 := M.getInfoPacked (M.maskToId m2)
  (¬ ∃ e : Fin 15, M.bitSet (M.colorMask p1 ci.1) e.1 = true ∧ (M.edgeU e.1 = u.1 ∨ M.edgeV e.1 = u.1)) ∧
  (¬ ∃ e : Fin 15, M.bitSet (M.colorMask p2 cj.1) e.1 = true ∧ (M.edgeU e.1 = u.1 ∨ M.edgeV e.1 = u.1)) ∧
  (¬ ∃ c1 : Fin 3, c1 ≠ ci ∧ ∃ e1 : Fin 15, M.bitSet (M.colorMask p1 c1.1) e1.1 = true ∧
      M.edgeU e1.1 ≠ u.1 ∧ M.edgeV e1.1 ≠ u.1 ∧
      ∃ c2 : Fin 3, c2 ≠ cj ∧ ∃ e2 : Fin 15, M.bitSet (M.colorMask p2 c2.1) e2.1 = true ∧
        M.edgeU e2.1 ≠ u.1 ∧ M.edgeV e2.1 ≠ u.1 ∧ M.edgesDisj e1.1 e2.1 = true)

private def thirdCol (c1 c2 : Fin 3) : Fin 3 :=
  ⟨(3 - (c1.1 + c2.1)) % 3, Nat.mod_lt _ (by omega)⟩

private lemma thirdCol_spec {c1 c2 : Fin 3} (hne : c1 ≠ c2) :
    (thirdCol c1 c2).1 = 3 - (c1.1 + c2.1) ∧ thirdCol c1 c2 ≠ c1 ∧ thirdCol c1 c2 ≠ c2 ∧
    ∀ c : Fin 3, c = c1 ∨ c = c2 ∨ c = thirdCol c1 c2 := by
  fin_cases c1 <;> fin_cases c2 <;> simp_all [thirdCol] <;> decide

private def T1NoConflict (m1 m2 : ℕ) (t1 t2 : Fin 6 × Fin 3 × Fin 3) : Prop :=
  let p1 := M.getInfoPacked (M.maskToId m1)
  let p2 := M.getInfoPacked (M.maskToId m2)
  ¬ (t1.1 = t2.1 ∧ (t1.2.1 = t2.2.1 ∨ t1.2.2 = t2.2.2)) ∧
  ¬ (t1.2.1 = t2.2.1 ∧ t1.2.2 = t2.2.2) ∧
  (t1.1 ≠ t2.1 → t1.2.1 ≠ t2.2.1 → t1.2.2 ≠ t2.2.2 →
    (∀ e : Fin 15, M.bitSet (M.colorMask p1 (thirdCol t1.2.1 t2.2.1).1) e.1 = true →
      M.edgeU e.1 = t1.1.1 ∨ M.edgeV e.1 = t1.1.1 ∨ M.edgeU e.1 = t2.1.1 ∨ M.edgeV e.1 = t2.1.1) ∧
    (∀ e : Fin 15, M.bitSet (M.colorMask p2 (thirdCol t1.2.2 t2.2.2).1) e.1 = true →
      M.edgeU e.1 = t1.1.1 ∨ M.edgeV e.1 = t1.1.1 ∨ M.edgeU e.1 = t2.1.1 ∨ M.edgeV e.1 = t2.1.1))

private def T1Valid (m1 m2 : ℕ) (S : Finset (Fin 6 × Fin 3 × Fin 3)) : Prop :=
  (∀ t ∈ S, T1Allowed m1 m2 t.1 t.2.1 t.2.2) ∧
  (∀ t1 ∈ S, ∀ t2 ∈ S, t1 ≠ t2 → T1NoConflict m1 m2 t1 t2)

private lemma T1Valid_card_le_9 {m1 m2 : ℕ} {S : Finset (Fin 6 × Fin 3 × Fin 3)} (hS : T1Valid m1 m2 S) :
    S.card ≤ 9 := by
  have hinj : Set.InjOn (fun t : Fin 6 × Fin 3 × Fin 3 => t.2) (S : Set _) := by
    intro t1 ht1 t2 ht2 heq
    by_contra hne
    have hnc := hS.2 t1 ht1 t2 ht2 hne
    exact hnc.2.1 ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  calc S.card = (S.image Prod.snd).card := (card_image_of_injOn hinj).symm
    _ ≤ (univ : Finset (Fin 3 × Fin 3)).card := card_le_card (subset_univ _)
    _ = 9 := by simp

private lemma T1Allowed_swap {m1 m2 : ℕ} {u : Fin 6} {ci cj : Fin 3}
    (h : T1Allowed m1 m2 u ci cj) : T1Allowed m2 m1 u cj ci := by
  refine ⟨h.2.1, h.1, fun ⟨c2, hc2, e2, he2, hu2, hv2, c1, hc1, e1, he1, hu1, hv1, hd⟩ => ?_⟩
  exact h.2.2 ⟨c1, hc1, e1, he1, hu1, hv1, c2, hc2, e2, he2, hu2, hv2, by rwa [edgesDisj_symm]⟩

private lemma T1Valid_swap {m1 m2 : ℕ} {S : Finset (Fin 6 × Fin 3 × Fin 3)} (hS : T1Valid m1 m2 S) :
    ∃ S', S'.card = S.card ∧ T1Valid m2 m1 S' := by
  let f : Fin 6 × Fin 3 × Fin 3 → Fin 6 × Fin 3 × Fin 3 := fun t => (t.1, t.2.2, t.2.1)
  have hf : Function.Injective f := fun ⟨u1, a1, b1⟩ ⟨u2, a2, b2⟩ h => by
    simp only [f, Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
  refine ⟨S.image f, card_image_of_injective S hf, ?_, ?_⟩
  · intro t ht; obtain ⟨⟨u, ci, cj⟩, hmem, rfl⟩ := mem_image.mp ht
    exact T1Allowed_swap (hS.1 _ hmem)
  · intro t1 ht1 t2 ht2 hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht1
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ht2
    have hab : a ≠ b := fun h => hne (congrArg f h)
    have hnc := hS.2 a ha b hb hab
    refine ⟨fun ⟨hu, hcc⟩ => hnc.1 ⟨hu, hcc.symm⟩, fun ⟨h1, h2⟩ => hnc.2.1 ⟨h2, h1⟩, ?_⟩
    intro hu hc1 hc2
    have h3 := hnc.2.2 hu hc2 hc1
    exact ⟨h3.2, h3.1⟩

-- IsColBlock: valid mask whose 3 canonical colors are pairwise-disjoint cross-hitting matchings
private def IsColBlock (m : ℕ) : Prop :=
  M.isValidMask m = true ∧
  let p := M.getInfoPacked (M.maskToId m)
  (∀ c : Fin 3, ∀ e1 < 15, ∀ e2 < 15, e1 ≠ e2 →
    M.bitSet (M.colorMask p c.1) e1 = true → M.bitSet (M.colorMask p c.1) e2 = true → M.edgesDisj e1 e2 = true) ∧
  (∀ c1 c2 : Fin 3, c1 ≠ c2 → ∀ e1 < 15, ∀ e2 < 15,
    M.bitSet (M.colorMask p c1.1) e1 = true → M.bitSet (M.colorMask p c2.1) e2 = true → M.edgesDisj e1 e2 = false)

private lemma perm6_edge_disj {vp : ℕ} (hvp : M.isPerm6 vp = true) {e1 e2 : ℕ} (he1 : e1 < 15) (he2 : e2 < 15) :
    M.edgesDisj (M.edgeIdx (M.vpApply vp (M.edgeU e1)) (M.vpApply vp (M.edgeV e1)))
      (M.edgeIdx (M.vpApply vp (M.edgeU e2)) (M.vpApply vp (M.edgeV e2))) = M.edgesDisj e1 e2 := by
  obtain ⟨hE, hP, _, _⟩ := edge_props_all
  let π := E19N21STS21.perm6Of vp hvp
  obtain ⟨huv1, hv1, _, _⟩ := hE e1 he1
  obtain ⟨huv2, hv2, _, _⟩ := hE e2 he2
  have hu1 : M.edgeU e1 < 6 := by omega
  have hu2 : M.edgeU e2 < 6 := by omega
  have hne1 : M.vpApply vp (M.edgeU e1) ≠ M.vpApply vp (M.edgeV e1) := fun h => by
    have := congrArg Fin.val (π.injective (Fin.ext (a := π ⟨M.edgeU e1, hu1⟩) (b := π ⟨M.edgeV e1, hv1⟩) h))
    dsimp at this; omega
  have hne2 : M.vpApply vp (M.edgeU e2) ≠ M.vpApply vp (M.edgeV e2) := fun h => by
    have := congrArg Fin.val (π.injective (Fin.ext (a := π ⟨M.edgeU e2, hu2⟩) (b := π ⟨M.edgeV e2, hv2⟩) h))
    dsimp at this; omega
  obtain ⟨_, hp1⟩ := hP (M.vpApply vp (M.edgeU e1)) (π ⟨M.edgeU e1, hu1⟩).2 (M.vpApply vp (M.edgeV e1)) (π ⟨M.edgeV e1, hv1⟩).2 hne1
  obtain ⟨_, hp2⟩ := hP (M.vpApply vp (M.edgeU e2)) (π ⟨M.edgeU e2, hu2⟩).2 (M.vpApply vp (M.edgeV e2)) (π ⟨M.edgeV e2, hv2⟩).2 hne2
  have pinj : ∀ a b, a < 6 → b < 6 → (M.vpApply vp a = M.vpApply vp b ↔ a = b) := fun a b ha hb => by
    constructor
    · intro h; exact congrArg Fin.val (π.injective (Fin.ext (a := π ⟨a, ha⟩) (b := π ⟨b, hb⟩) h))
    · intro h; rw [h]
  unfold M.edgesDisj
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_decide, decide_eq_false_iff_not]
  rcases hp1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hp2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · rw [h1a, h1b, h2a, h2b]
    simp only [pinj _ _ hu1 hu2, pinj _ _ hu1 hv2, pinj _ _ hv1 hu2, pinj _ _ hv1 hv2]
  · rw [h1a, h1b, h2a, h2b]
    simp only [pinj _ _ hu1 hu2, pinj _ _ hu1 hv2, pinj _ _ hv1 hu2, pinj _ _ hv1 hv2]
    constructor <;> rintro ⟨⟨⟨a, b⟩, c⟩, d⟩ <;> exact ⟨⟨⟨b, a⟩, d⟩, c⟩
  · rw [h1a, h1b, h2a, h2b]
    simp only [pinj _ _ hu1 hu2, pinj _ _ hu1 hv2, pinj _ _ hv1 hu2, pinj _ _ hv1 hv2]
    constructor <;> rintro ⟨⟨⟨a, b⟩, c⟩, d⟩ <;> exact ⟨⟨⟨c, d⟩, a⟩, b⟩
  · rw [h1a, h1b, h2a, h2b]
    simp only [pinj _ _ hu1 hu2, pinj _ _ hu1 hv2, pinj _ _ hv1 hu2, pinj _ _ hv1 hv2]
    constructor <;> rintro ⟨⟨⟨a, b⟩, c⟩, d⟩ <;> exact ⟨⟨⟨d, c⟩, b⟩, a⟩

private lemma perm6_edge_inj {vp : ℕ} (hvp : M.isPerm6 vp = true) {e1 e2 : ℕ} (he1 : e1 < 15) (he2 : e2 < 15)
    (heq : M.edgeIdx (M.vpApply vp (M.edgeU e1)) (M.vpApply vp (M.edgeV e1)) =
           M.edgeIdx (M.vpApply vp (M.edgeU e2)) (M.vpApply vp (M.edgeV e2))) : e1 = e2 := by
  obtain ⟨hE, _, _, _⟩ := edge_props_all
  let π := E19N21STS21.perm6Of vp hvp
  obtain ⟨huv1, hv1, huv1i, _⟩ := hE e1 he1
  obtain ⟨huv2, hv2, huv2i, _⟩ := hE e2 he2
  have hu1 : M.edgeU e1 < 6 := by omega
  have hu2 : M.edgeU e2 < 6 := by omega
  have hne1 : M.vpApply vp (M.edgeU e1) ≠ M.vpApply vp (M.edgeV e1) := fun h => by
    have := congrArg Fin.val (π.injective (Fin.ext (a := π ⟨M.edgeU e1, hu1⟩) (b := π ⟨M.edgeV e1, hv1⟩) h))
    dsimp at this; omega
  have hne2 : M.vpApply vp (M.edgeU e2) ≠ M.vpApply vp (M.edgeV e2) := fun h => by
    have := congrArg Fin.val (π.injective (Fin.ext (a := π ⟨M.edgeU e2, hu2⟩) (b := π ⟨M.edgeV e2, hv2⟩) h))
    dsimp at this; omega
  rcases (edgeIdx_eq_iff (π ⟨M.edgeU e1, hu1⟩).2 (π ⟨M.edgeV e1, hv1⟩).2 hne1
      (π ⟨M.edgeU e2, hu2⟩).2 (π ⟨M.edgeV e2, hv2⟩).2 hne2).mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hu : M.edgeU e1 = M.edgeU e2 := congrArg Fin.val (π.injective (Fin.ext (a := π ⟨M.edgeU e1, hu1⟩) (b := π ⟨M.edgeU e2, hu2⟩) ha))
    have hv : M.edgeV e1 = M.edgeV e2 := congrArg Fin.val (π.injective (Fin.ext (a := π ⟨M.edgeV e1, hv1⟩) (b := π ⟨M.edgeV e2, hv2⟩) hb))
    rw [← huv1i, hu, hv, huv2i]
  · have hu : M.edgeU e1 = M.edgeV e2 := congrArg Fin.val (π.injective (Fin.ext (a := π ⟨M.edgeU e1, hu1⟩) (b := π ⟨M.edgeV e2, hv2⟩) ha))
    have hv : M.edgeV e1 = M.edgeU e2 := congrArg Fin.val (π.injective (Fin.ext (a := π ⟨M.edgeV e1, hv1⟩) (b := π ⟨M.edgeU e2, hu2⟩) hb))
    omega

private lemma IsColBlock_perm {vp m : ℕ} (hvp : M.isPerm6 vp = true) (hB : IsColBlock m) :
    let m' := M.applyVPMask vp (M.getInfoPacked (M.maskToId m))
    IsColBlock m' ∧
    ∃ σ : Equiv.Perm (Fin 3), ∀ (c : Fin 3) (e' : ℕ),
      M.bitSet (M.colorMask (M.getInfoPacked (M.maskToId m')) (σ c).1) e' = true ↔
        ∃ e < 15, M.bitSet (M.colorMask (M.getInfoPacked (M.maskToId m)) c.1) e = true ∧
          M.edgeIdx (M.vpApply vp (M.edgeU e)) (M.vpApply vp (M.edgeV e)) = e' := by
  obtain ⟨hE, hP, _, _⟩ := edge_props_all
  let π := E19N21STS21.perm6Of vp hvp
  set p := M.getInfoPacked (M.maskToId m)
  let mapE : ℕ → ℕ := fun e => M.edgeIdx (M.vpApply vp (M.edgeU e)) (M.vpApply vp (M.edgeV e))
  have hmap_lt : ∀ e < 15, mapE e < 15 := fun e he => by
    obtain ⟨huv, hv, _, _⟩ := hE e he
    have hu : M.edgeU e < 6 := by omega
    have hne : M.vpApply vp (M.edgeU e) ≠ M.vpApply vp (M.edgeV e) := fun h => by
      have := congrArg Fin.val (π.injective (Fin.ext (a := π ⟨M.edgeU e, hu⟩) (b := π ⟨M.edgeV e, hv⟩) h))
      dsimp at this; omega
    exact (hP (M.vpApply vp (M.edgeU e)) (π ⟨M.edgeU e, hu⟩).2 (M.vpApply vp (M.edgeV e)) (π ⟨M.edgeV e, hv⟩).2 hne).1
  let mc : Fin 3 → ℕ := fun c =>
    ∑ e' ∈ ((Finset.range 15).filter fun e => M.bitSet (M.colorMask p c.1) e = true).image mapE, 2 ^ e'
  have hmc_bit : ∀ c : Fin 3, ∀ e', M.bitSet (mc c) e' = true ↔
      ∃ e < 15, M.bitSet (M.colorMask p c.1) e = true ∧ mapE e = e' := fun c e' => by
    simp only [mc, bitSet_sum_finset, decide_eq_true_eq, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨e, ⟨he, hbc⟩, rfl⟩; exact ⟨e, he, hbc, rfl⟩
    · rintro ⟨e, he, hbc, rfl⟩; exact ⟨e, ⟨he, hbc⟩, rfl⟩
  have hmc_lt : ∀ c : Fin 3, mc c < 32768 := fun c =>
    lt_two_pow_of_bitSet_false (k := 15) fun e' he' => by
      cases hb : M.bitSet (mc c) e'
      · rfl
      · obtain ⟨e, he, _, hme⟩ := (hmc_bit c e').mp hb
        have := hmap_lt e he; omega
  have hmc_match : ∀ c : Fin 3, ∀ e1 < 15, ∀ e2 < 15, e1 ≠ e2 →
      M.bitSet (mc c) e1 = true → M.bitSet (mc c) e2 = true → M.edgesDisj e1 e2 = true := by
    intro c e1 _ e2 _ hne hb1 hb2
    obtain ⟨a1, ha1, hba1, rfl⟩ := (hmc_bit c e1).mp hb1
    obtain ⟨a2, ha2, hba2, rfl⟩ := (hmc_bit c e2).mp hb2
    have hnea : a1 ≠ a2 := fun h => hne (by rw [h])
    rw [perm6_edge_disj hvp ha1 ha2]
    exact hB.2.1 c a1 ha1 a2 ha2 hnea hba1 hba2
  have hmc_disj : ∀ c1 c2 : Fin 3, c1 ≠ c2 → ∀ e < 15, !(M.bitSet (mc c1) e && M.bitSet (mc c2) e) = true := by
    intro c1 c2 hne e _
    by_contra h
    have h12 : M.bitSet (mc c1) e = true ∧ M.bitSet (mc c2) e = true := by
      revert h; cases M.bitSet (mc c1) e <;> cases M.bitSet (mc c2) e <;> simp
    obtain ⟨a1, ha1, hba1, hma1⟩ := (hmc_bit c1 e).mp h12.1
    obtain ⟨a2, ha2, hba2, hma2⟩ := (hmc_bit c2 e).mp h12.2
    have heq : a1 = a2 := perm6_edge_inj hvp ha1 ha2 (hma1.trans hma2.symm)
    subst heq
    have hd := valid_color_disj hB.1 hne a1
    rw [hba1, hba2] at hd; simp at hd
  have hmc_cross : ∀ c1 c2 : Fin 3, c1 ≠ c2 → ∀ e1 < 15, ∀ e2 < 15,
      M.bitSet (mc c1) e1 = true → M.bitSet (mc c2) e2 = true → M.edgesDisj e1 e2 = false := by
    intro c1 c2 hne e1 _ e2 _ hb1 hb2
    obtain ⟨a1, ha1, hba1, rfl⟩ := (hmc_bit c1 e1).mp hb1
    obtain ⟨a2, ha2, hba2, rfl⟩ := (hmc_bit c2 e2).mp hb2
    rw [perm6_edge_disj hvp ha1 ha2]
    exact hB.2.2 c1 c2 hne a1 ha1 a2 ha2 hba1 hba2
  have hsum_eq : mc 0 + mc 1 + mc 2 = M.applyVPMask vp p := by
    have hd01 : ∀ e, !(M.bitSet (mc 0) e && M.bitSet (mc 1) e) = true :=
      (masksDisj15_iff_all (hmc_lt 0)).mp ((masksDisj15_iff ..).mpr (hmc_disj 0 1 (by decide)))
    have hd02 : ∀ e, !(M.bitSet (mc 0) e && M.bitSet (mc 2) e) = true :=
      (masksDisj15_iff_all (hmc_lt 0)).mp ((masksDisj15_iff ..).mpr (hmc_disj 0 2 (by decide)))
    have hd12 : ∀ e, !(M.bitSet (mc 1) e && M.bitSet (mc 2) e) = true :=
      (masksDisj15_iff_all (hmc_lt 1)).mp ((masksDisj15_iff ..).mpr (hmc_disj 1 2 (by decide)))
    have hd012 := disj_add_of_disj hd01 hd02 hd12
    apply eq_of_bitSet_eq; intro e'
    apply Bool.eq_iff_iff.mpr
    rw [bitSet_add_disj hd012 e', bitSet_add_disj hd01 e', Bool.or_eq_true, Bool.or_eq_true,
      hmc_bit 0 e', hmc_bit 1 e', hmc_bit 2 e', applyVPMask_bitSet hvp hB.1 e']
    constructor
    · rintro ((⟨e, he, hbc, hme⟩ | ⟨e, he, hbc, hme⟩) | ⟨e, he, hbc, hme⟩)
      · exact ⟨e, he, (valid_color_subset hB.1 0 hbc).2, hme⟩
      · exact ⟨e, he, (valid_color_subset hB.1 1 hbc).2, hme⟩
      · exact ⟨e, he, (valid_color_subset hB.1 2 hbc).2, hme⟩
    · rintro ⟨e, he, hbm, hme⟩
      obtain ⟨c, hbc⟩ := valid_color_partition hB.1 hbm
      fin_cases c
      · exact Or.inl (Or.inl ⟨e, he, hbc, hme⟩)
      · exact Or.inl (Or.inr ⟨e, he, hbc, hme⟩)
      · exact Or.inr ⟨e, he, hbc, hme⟩
  obtain ⟨hv', σ, hσ0, hσ1, hσ2⟩ := validTriples_sound (hmc_lt 0) (hmc_lt 1) (hmc_lt 2)
    (hmc_match 0) (hmc_match 1) (hmc_match 2)
    (hmc_disj 0 1 (by decide)) (hmc_disj 0 2 (by decide)) (hmc_disj 1 2 (by decide))
    (hmc_cross 0 1 (by decide)) (hmc_cross 0 2 (by decide)) (hmc_cross 1 2 (by decide))
  rw [hsum_eq] at hv' hσ0 hσ1 hσ2
  have hσ_all : ∀ c : Fin 3, M.colorMask (M.getInfoPacked (M.maskToId (M.applyVPMask vp p))) (σ c).1 = mc c := fun c => by
    fin_cases c; exact hσ0; exact hσ1; exact hσ2
  refine ⟨⟨hv', ?_, ?_⟩, σ, fun c e' => by rw [hσ_all c, hmc_bit c e']⟩
  · intro c e1 he1 e2 he2 hne hb1 hb2
    have hce : M.colorMask (M.getInfoPacked (M.maskToId (M.applyVPMask vp p))) c.1 = mc (σ.symm c) := by
      have := hσ_all (σ.symm c); simpa using this
    rw [hce] at hb1 hb2; exact hmc_match (σ.symm c) e1 he1 e2 he2 hne hb1 hb2
  · intro c1 c2 hne e1 he1 e2 he2 hb1 hb2
    have hce1 : M.colorMask (M.getInfoPacked (M.maskToId (M.applyVPMask vp p))) c1.1 = mc (σ.symm c1) := by
      have := hσ_all (σ.symm c1); simpa using this
    have hce2 : M.colorMask (M.getInfoPacked (M.maskToId (M.applyVPMask vp p))) c2.1 = mc (σ.symm c2) := by
      have := hσ_all (σ.symm c2); simpa using this
    rw [hce1] at hb1; rw [hce2] at hb2
    exact hmc_cross (σ.symm c1) (σ.symm c2) (σ.symm.injective.ne hne) e1 he1 e2 he2 hb1 hb2

private lemma perm6_edge_hits_iff {vp : ℕ} (hvp : M.isPerm6 vp = true) {e : ℕ} (he : e < 15) (u : Fin 6) :
    let e' := M.edgeIdx (M.vpApply vp (M.edgeU e)) (M.vpApply vp (M.edgeV e))
    (M.edgeU e' = M.vpApply vp u.1 ∨ M.edgeV e' = M.vpApply vp u.1) ↔ (M.edgeU e = u.1 ∨ M.edgeV e = u.1) := by
  obtain ⟨hE, hP, _, _⟩ := edge_props_all
  let π := E19N21STS21.perm6Of vp hvp
  obtain ⟨huv, hv, _, _⟩ := hE e he
  have hu : M.edgeU e < 6 := by omega
  have hne : M.vpApply vp (M.edgeU e) ≠ M.vpApply vp (M.edgeV e) := fun h => by
    have := congrArg Fin.val (π.injective (Fin.ext (a := π ⟨M.edgeU e, hu⟩) (b := π ⟨M.edgeV e, hv⟩) h))
    dsimp at this; omega
  obtain ⟨_, hp⟩ := hP (M.vpApply vp (M.edgeU e)) (π ⟨M.edgeU e, hu⟩).2 (M.vpApply vp (M.edgeV e)) (π ⟨M.edgeV e, hv⟩).2 hne
  have pinj : ∀ a, a < 6 → (M.vpApply vp a = M.vpApply vp u.1 ↔ a = u.1) := fun a ha => by
    constructor
    · intro h; exact congrArg Fin.val (π.injective (Fin.ext (a := π ⟨a, ha⟩) (b := π u) h))
    · intro h; rw [h]
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · dsimp only; rw [h1, h2, pinj _ hu, pinj _ hv]
  · dsimp only; rw [h1, h2, pinj _ hu, pinj _ hv]; exact or_comm

private lemma T1Valid_perm {vp m1 m2 : ℕ} (hvp : M.isPerm6 vp = true)
    (hB1 : IsColBlock m1) (hB2 : IsColBlock m2)
    {m1' m2' : ℕ} (hm1' : M.applyVPMask vp (M.getInfoPacked (M.maskToId m1)) = m1')
    (hm2' : M.applyVPMask vp (M.getInfoPacked (M.maskToId m2)) = m2') :
    let π := E19N21STS21.perm6Of vp hvp
    (∀ u ci cj, T1Allowed m1 m2 u ci cj → ∃ ci' cj', T1Allowed m1' m2' (π u) ci' cj') ∧
    (∀ S, T1Valid m1 m2 S → ∃ S', S'.card = S.card ∧ T1Valid m1' m2' S') := by
  obtain ⟨_, σ1, hσ1⟩ := IsColBlock_perm hvp hB1
  obtain ⟨_, σ2, hσ2⟩ := IsColBlock_perm hvp hB2
  rw [hm1'] at hσ1; rw [hm2'] at hσ2
  let π := E19N21STS21.perm6Of vp hvp
  have hallow : ∀ u ci cj, T1Allowed m1 m2 u ci cj → T1Allowed m1' m2' (π u) (σ1 ci) (σ2 cj) := by
    intro u ci cj ⟨ha1, ha2, ha3⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨e', hbe', huv'⟩
      obtain ⟨e, he, hbe, heq⟩ := (hσ1 ci e'.1).mp hbe'
      rw [← heq] at huv'
      have := (perm6_edge_hits_iff hvp he u).mp huv'
      exact ha1 ⟨⟨e, he⟩, hbe, this⟩
    · rintro ⟨e', hbe', huv'⟩
      obtain ⟨e, he, hbe, heq⟩ := (hσ2 cj e'.1).mp hbe'
      rw [← heq] at huv'
      have := (perm6_edge_hits_iff hvp he u).mp huv'
      exact ha2 ⟨⟨e, he⟩, hbe, this⟩
    · rintro ⟨c1', hc1', e1', hbe1', hu1', hv1', c2', hc2', e2', hbe2', hu2', hv2', hd'⟩
      have h1 := hσ1 (σ1.symm c1') e1'.1; simp only [Equiv.apply_symm_apply] at h1
      obtain ⟨e1, he1, hbe1, heq1⟩ := h1.mp hbe1'
      have h2 := hσ2 (σ2.symm c2') e2'.1; simp only [Equiv.apply_symm_apply] at h2
      obtain ⟨e2, he2, hbe2, heq2⟩ := h2.mp hbe2'
      rw [← heq1] at hu1' hv1' hd'; rw [← heq2] at hu2' hv2' hd'
      have hnot1 : ¬ (M.edgeU e1 = u.1 ∨ M.edgeV e1 = u.1) := fun h => by
        rcases (perm6_edge_hits_iff hvp he1 u).mpr h with h' | h' <;> contradiction
      have hnot2 : ¬ (M.edgeU e2 = u.1 ∨ M.edgeV e2 = u.1) := fun h => by
        rcases (perm6_edge_hits_iff hvp he2 u).mpr h with h' | h' <;> contradiction
      rw [perm6_edge_disj hvp he1 he2] at hd'
      exact ha3 ⟨σ1.symm c1', fun h => hc1' (by rw [← h, Equiv.apply_symm_apply]),
        ⟨e1, he1⟩, hbe1, fun h => hnot1 (Or.inl h), fun h => hnot1 (Or.inr h),
        σ2.symm c2', fun h => hc2' (by rw [← h, Equiv.apply_symm_apply]),
        ⟨e2, he2⟩, hbe2, fun h => hnot2 (Or.inl h), fun h => hnot2 (Or.inr h), hd'⟩
  refine ⟨fun u ci cj h => ⟨σ1 ci, σ2 cj, hallow u ci cj h⟩, fun S hS => ?_⟩
  let f : Fin 6 × Fin 3 × Fin 3 → Fin 6 × Fin 3 × Fin 3 := fun t => (π t.1, σ1 t.2.1, σ2 t.2.2)
  have hf : Function.Injective f := fun ⟨u1, a1, b1⟩ ⟨u2, a2, b2⟩ h => by
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (π.injective h.1) (Prod.ext (σ1.injective h.2.1) (σ2.injective h.2.2))
  have third_perm : ∀ (σ : Equiv.Perm (Fin 3)) (a b : Fin 3), a ≠ b → thirdCol (σ a) (σ b) = σ (thirdCol a b) := by
    intro σ a b hab
    obtain ⟨_, h1, h2, hall⟩ := thirdCol_spec (σ.injective.ne hab)
    obtain ⟨_, h1', h2', _⟩ := thirdCol_spec hab
    rcases hall (σ (thirdCol a b)) with h | h | h
    · exact (h1' (σ.injective h)).elim
    · exact (h2' (σ.injective h)).elim
    · exact h.symm
  refine ⟨S.image f, card_image_of_injective S hf, ?_, ?_⟩
  · intro t ht; obtain ⟨⟨u, ci, cj⟩, hmem, rfl⟩ := mem_image.mp ht
    exact hallow u ci cj (hS.1 _ hmem)
  · intro t1 ht1 t2 ht2 hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht1
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ht2
    have hab : a ≠ b := fun h => hne (congrArg f h)
    have hnc := hS.2 a ha b hb hab
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hu, hcc⟩
      exact hnc.1 ⟨π.injective hu, hcc.imp (fun h => σ1.injective h) (fun h => σ2.injective h)⟩
    · rintro ⟨hc1, hc2⟩
      exact hnc.2.1 ⟨σ1.injective hc1, σ2.injective hc2⟩
    · intro hu hc1 hc2
      have hua : a.1 ≠ b.1 := fun h => hu (congrArg π h)
      have hca : a.2.1 ≠ b.2.1 := fun h => hc1 (congrArg σ1 h)
      have hcb : a.2.2 ≠ b.2.2 := fun h => hc2 (congrArg σ2 h)
      obtain ⟨h3a, h3b⟩ := hnc.2.2 hua hca hcb
      constructor
      · intro e' hbe'
        rw [third_perm σ1 a.2.1 b.2.1 hca] at hbe'
        obtain ⟨e, he, hbe, heq⟩ := (hσ1 (thirdCol a.2.1 b.2.1) e'.1).mp hbe'
        rw [← heq]
        rcases h3a ⟨e, he⟩ hbe with h1 | h1 | h2 | h2
        · rcases (perm6_edge_hits_iff hvp he a.1).mpr (Or.inl h1) with h' | h' <;> simp [f, h', π, perm6Of_val]
        · rcases (perm6_edge_hits_iff hvp he a.1).mpr (Or.inr h1) with h' | h' <;> simp [f, h', π, perm6Of_val]
        · rcases (perm6_edge_hits_iff hvp he b.1).mpr (Or.inl h2) with h' | h' <;> simp [f, h', π, perm6Of_val]
        · rcases (perm6_edge_hits_iff hvp he b.1).mpr (Or.inr h2) with h' | h' <;> simp [f, h', π, perm6Of_val]
      · intro e' hbe'
        rw [third_perm σ2 a.2.2 b.2.2 hcb] at hbe'
        obtain ⟨e, he, hbe, heq⟩ := (hσ2 (thirdCol a.2.2 b.2.2) e'.1).mp hbe'
        rw [← heq]
        rcases h3b ⟨e, he⟩ hbe with h1 | h1 | h2 | h2
        · rcases (perm6_edge_hits_iff hvp he a.1).mpr (Or.inl h1) with h' | h' <;> simp [f, h', π, perm6Of_val]
        · rcases (perm6_edge_hits_iff hvp he a.1).mpr (Or.inr h1) with h' | h' <;> simp [f, h', π, perm6Of_val]
        · rcases (perm6_edge_hits_iff hvp he b.1).mpr (Or.inl h2) with h' | h' <;> simp [f, h', π, perm6Of_val]
        · rcases (perm6_edge_hits_iff hvp he b.1).mpr (Or.inr h2) with h' | h' <;> simp [f, h', π, perm6Of_val]

-- Elementary C4 theorem: cap <= 4 always, and cap <= 3 if some (u, ci, 2) in S has u in S4!
private lemma T1Valid_C4 {m1 m2 : ℕ} (hB2 : IsColBlock m2)
    (hC4 : M.hasC4Info (M.getInfoPacked (M.maskToId m2)) = true)
    {S : Finset (Fin 6 × Fin 3 × Fin 3)} (hS : T1Valid m1 m2 S) :
    S.card ≤ 4 ∧
    ((∃ t ∈ S, t.2.2 = 2 ∧
        ∃ e : Fin 15, M.bitSet (M.infC0 (M.getInfoPacked (M.maskToId m2))) e.1 = true ∧
          (M.edgeU e.1 = t.1.1 ∨ M.edgeV e.1 = t.1.1)) → S.card ≤ 3) := by
  obtain ⟨hE, _, _, _⟩ := edge_props_all
  set p2 := M.getInfoPacked (M.maskToId m2)
  unfold M.hasC4Info at hC4
  simp only [Bool.and_eq_true, nat_beq_eq_decide, decide_eq_true_eq] at hC4
  obtain ⟨hpop0, hpop1⟩ := hC4
  rw [pop15_eq_card] at hpop0 hpop1
  obtain ⟨e0a, e0b, he0ne, hE0⟩ := card_eq_two.mp hpop0
  obtain ⟨e1a, e1b, he1ne, hE1⟩ := card_eq_two.mp hpop1
  have hmem0a := mem_filter.mp (hE0 ▸ show e0a ∈ ({e0a, e0b} : Finset ℕ) by simp)
  have hmem0b := mem_filter.mp (hE0 ▸ show e0b ∈ ({e0a, e0b} : Finset ℕ) by simp)
  have hmem1a := mem_filter.mp (hE1 ▸ show e1a ∈ ({e1a, e1b} : Finset ℕ) by simp)
  have hmem1b := mem_filter.mp (hE1 ▸ show e1b ∈ ({e1a, e1b} : Finset ℕ) by simp)
  have he0a_lt := mem_range.mp hmem0a.1; have he0b_lt := mem_range.mp hmem0b.1
  have he1a_lt := mem_range.mp hmem1a.1; have he1b_lt := mem_range.mp hmem1b.1
  let S4 : Finset (Fin 6) := univ.filter fun u =>
    ∃ e : Fin 15, M.bitSet (M.infC0 p2) e.1 = true ∧ (M.edgeU e.1 = u.1 ∨ M.edgeV e.1 = u.1)
  have hS4_card : S4.card = 4 := by
    have hd0 := hB2.2.1 0 e0a he0a_lt e0b he0b_lt he0ne hmem0a.2 hmem0b.2
    unfold M.edgesDisj at hd0
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_decide, decide_eq_false_iff_not] at hd0
    obtain ⟨huv0a, hv0a, _, _⟩ := hE e0a he0a_lt
    obtain ⟨huv0b, hv0b, _, _⟩ := hE e0b he0b_lt
    have hS4_eq : S4 = {⟨M.edgeU e0a, by omega⟩, ⟨M.edgeV e0a, hv0a⟩, ⟨M.edgeU e0b, by omega⟩, ⟨M.edgeV e0b, hv0b⟩} := by
      ext u; simp only [S4, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
      constructor
      · rintro ⟨e, hbe, huv⟩
        have he_in : e.1 ∈ ({e0a, e0b} : Finset ℕ) := by
          rw [← hE0]; exact mem_filter.mpr ⟨mem_range.mpr e.2, hbe⟩
        simp only [mem_insert, mem_singleton] at he_in
        rcases he_in with heq | heq <;> rw [heq] at huv <;> rcases huv with h | h <;> simp [h]
      · rintro (h | h | h | h)
        · exact ⟨⟨e0a, he0a_lt⟩, hmem0a.2, Or.inl h.symm⟩
        · exact ⟨⟨e0a, he0a_lt⟩, hmem0a.2, Or.inr h.symm⟩
        · exact ⟨⟨e0b, he0b_lt⟩, hmem0b.2, Or.inl h.symm⟩
        · exact ⟨⟨e0b, he0b_lt⟩, hmem0b.2, Or.inr h.symm⟩
    rw [hS4_eq, card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or]; omega
    · simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or]; omega
  have hc1_sub_S4 : ∀ e : Fin 15, M.bitSet (M.infC1 p2) e.1 = true →
      (⟨M.edgeU e.1, by have := hE e.1 e.2; omega⟩ : Fin 6) ∈ S4 ∧
      (⟨M.edgeV e.1, (hE e.1 e.2).2.1⟩ : Fin 6) ∈ S4 := by
    intro e hbe
    have hcrossA := hB2.2.2 0 1 (by decide) e0a he0a_lt e.1 e.2 hmem0a.2 hbe
    have hcrossB := hB2.2.2 0 1 (by decide) e0b he0b_lt e.1 e.2 hmem0b.2 hbe
    have hd0 := hB2.2.1 0 e0a he0a_lt e0b he0b_lt he0ne hmem0a.2 hmem0b.2
    unfold M.edgesDisj at hcrossA hcrossB hd0
    simp only [Bool.and_eq_true, Bool.and_eq_false_iff, Bool.not_eq_true', Bool.not_eq_false',
      nat_beq_eq_decide, decide_eq_false_iff_not, decide_eq_true_eq] at hcrossA hcrossB hd0
    have hmem : ∀ w : Fin 6, (M.edgeU e0a = w.1 ∨ M.edgeV e0a = w.1 ∨ M.edgeU e0b = w.1 ∨ M.edgeV e0b = w.1) → w ∈ S4 := by
      intro w hw; simp only [S4, mem_filter, mem_univ, true_and]
      rcases hw with h | h | h | h
      · exact ⟨⟨e0a, he0a_lt⟩, hmem0a.2, Or.inl h⟩
      · exact ⟨⟨e0a, he0a_lt⟩, hmem0a.2, Or.inr h⟩
      · exact ⟨⟨e0b, he0b_lt⟩, hmem0b.2, Or.inl h⟩
      · exact ⟨⟨e0b, he0b_lt⟩, hmem0b.2, Or.inr h⟩
    have huv := (hE e.1 e.2).1
    constructor
    · apply hmem; dsimp; omega
    · apply hmem; dsimp; omega
  have hS4_c1 : ∀ u : Fin 6, u ∈ S4 ↔ ∃ e : Fin 15, M.bitSet (M.infC1 p2) e.1 = true ∧ (M.edgeU e.1 = u.1 ∨ M.edgeV e.1 = u.1) := by
    let S4' : Finset (Fin 6) := univ.filter fun u =>
      ∃ e : Fin 15, M.bitSet (M.infC1 p2) e.1 = true ∧ (M.edgeU e.1 = u.1 ∨ M.edgeV e.1 = u.1)
    have hsub : S4' ⊆ S4 := by
      intro u hu; obtain ⟨e, hbe, huv⟩ := (mem_filter.mp hu).2
      obtain ⟨h1, h2⟩ := hc1_sub_S4 e hbe
      rcases huv with h | h
      · have hequ : u = ⟨M.edgeU e.1, by have := hE e.1 e.2; omega⟩ := Fin.ext h.symm
        rwa [hequ]
      · have hequ : u = ⟨M.edgeV e.1, (hE e.1 e.2).2.1⟩ := Fin.ext h.symm
        rwa [hequ]
    have hcard' : S4'.card = 4 := by
      have hd1 := hB2.2.1 1 e1a he1a_lt e1b he1b_lt he1ne hmem1a.2 hmem1b.2
      unfold M.edgesDisj at hd1
      simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_decide, decide_eq_false_iff_not] at hd1
      obtain ⟨huv1a, hv1a, _, _⟩ := hE e1a he1a_lt
      obtain ⟨huv1b, hv1b, _, _⟩ := hE e1b he1b_lt
      have heq : S4' = {⟨M.edgeU e1a, by omega⟩, ⟨M.edgeV e1a, hv1a⟩, ⟨M.edgeU e1b, by omega⟩, ⟨M.edgeV e1b, hv1b⟩} := by
        ext u; simp only [S4', mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨e, hbe, huv⟩
          have he_in : e.1 ∈ ({e1a, e1b} : Finset ℕ) := by
            rw [← hE1]; exact mem_filter.mpr ⟨mem_range.mpr e.2, hbe⟩
          simp only [mem_insert, mem_singleton] at he_in
          rcases he_in with heq | heq <;> rw [heq] at huv <;> rcases huv with h | h <;> simp [h]
        · rintro (h | h | h | h)
          · exact ⟨⟨e1a, he1a_lt⟩, hmem1a.2, Or.inl h.symm⟩
          · exact ⟨⟨e1a, he1a_lt⟩, hmem1a.2, Or.inr h.symm⟩
          · exact ⟨⟨e1b, he1b_lt⟩, hmem1b.2, Or.inl h.symm⟩
          · exact ⟨⟨e1b, he1b_lt⟩, hmem1b.2, Or.inr h.symm⟩
      rw [heq, card_insert_of_notMem, card_insert_of_notMem, card_pair]
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or]; omega
      · simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or]; omega
    have heq_sets : S4' = S4 := eq_of_subset_of_card_le hsub (by omega)
    intro u; rw [← heq_sets]; simp [S4']
  let Uout : Finset (Fin 6) := univ \ S4
  have hUout_card : Uout.card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS4_card]
  obtain ⟨u4, u5, hu45, hUout_eq⟩ := card_eq_two.mp hUout_card
  let S01 := S.filter fun t => t.2.2 ≠ 2
  let S2 := S.filter fun t => t.2.2 = 2
  have hS_split : S.card = S01.card + S2.card := by
    have hU : S01 ∪ S2 = S := by
      ext t; simp only [S01, S2, mem_union, mem_filter]
      by_cases h : t.2.2 = 2 <;> simp [h]
    rw [← hU, card_union_of_disjoint]
    exact disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
  have hS01_u : ∀ t ∈ S01, t.1 = u4 ∨ t.1 = u5 := by
    intro t ht
    have htS := (mem_filter.mp ht).1; have hne2 := (mem_filter.mp ht).2
    have hall := (hS.1 t htS).2.1
    have hnotS4 : t.1 ∉ S4 := by
      intro hin
      have hc01 : t.2.2 = 0 ∨ t.2.2 = 1 := by
        generalize hc : t.2.2 = c at hne2 ⊢; fin_cases c <;> simp_all
      rcases hc01 with h0 | h1
      · rw [h0] at hall; exact hall (mem_filter.mp hin).2
      · rw [h1] at hall; exact hall ((hS4_c1 t.1).mp hin)
    have hinU : t.1 ∈ Uout := mem_sdiff.mpr ⟨mem_univ _, hnotS4⟩
    rw [hUout_eq, mem_insert, mem_singleton] at hinU; exact hinU
  have hkey : ∀ t2 ∈ S2, ∀ t01 ∈ S01, t2.1 = t01.1 ∨ t2.2.1 = t01.2.1 := by
    intro t2 ht2 t01 ht01
    by_contra h
    push Not at h
    have ht2S := (mem_filter.mp ht2).1; have ht2c := (mem_filter.mp ht2).2
    have ht01S := (mem_filter.mp ht01).1; have ht01c := (mem_filter.mp ht01).2
    have hne : t2 ≠ t01 := fun heq => ht01c (heq ▸ ht2c)
    have hcne : t2.2.2 ≠ t01.2.2 := fun heq => ht01c (heq ▸ ht2c)
    have htypeB := (hS.2 t2 ht2S t01 ht01S hne).2.2 h.1 h.2 hcne |>.2
    have hnotS4 : t01.1 ∉ S4 := by
      have hin : t01.1 ∈ Uout := by rw [hUout_eq, mem_insert, mem_singleton]; exact hS01_u t01 ht01
      exact (mem_sdiff.mp hin).2
    have hc01 : t01.2.2 = 0 ∨ t01.2.2 = 1 := by
      generalize hc : t01.2.2 = c at ht01c ⊢; fin_cases c <;> simp_all
    rcases hc01 with h0 | h1
    · have hth : thirdCol t2.2.2 t01.2.2 = 1 := by rw [ht2c, h0]; decide
      rw [hth] at htypeB
      have hA := htypeB ⟨e1a, he1a_lt⟩ hmem1a.2
      have hB := htypeB ⟨e1b, he1b_lt⟩ hmem1b.2
      dsimp only at hA hB
      have hA_not01 : M.edgeU e1a ≠ t01.1.1 ∧ M.edgeV e1a ≠ t01.1.1 := by
        constructor <;> intro heq <;> apply hnotS4 <;> rw [hS4_c1]
        · exact ⟨⟨e1a, he1a_lt⟩, hmem1a.2, Or.inl heq⟩
        · exact ⟨⟨e1a, he1a_lt⟩, hmem1a.2, Or.inr heq⟩
      have hB_not01 : M.edgeU e1b ≠ t01.1.1 ∧ M.edgeV e1b ≠ t01.1.1 := by
        constructor <;> intro heq <;> apply hnotS4 <;> rw [hS4_c1]
        · exact ⟨⟨e1b, he1b_lt⟩, hmem1b.2, Or.inl heq⟩
        · exact ⟨⟨e1b, he1b_lt⟩, hmem1b.2, Or.inr heq⟩
      have hd1 := hB2.2.1 1 e1a he1a_lt e1b he1b_lt he1ne hmem1a.2 hmem1b.2
      unfold M.edgesDisj at hd1
      simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_decide, decide_eq_false_iff_not] at hd1
      rcases hA with hA | hA | hA | hA <;> rcases hB with hB | hB | hB | hB <;> omega
    · have hth : thirdCol t2.2.2 t01.2.2 = 0 := by rw [ht2c, h1]; decide
      rw [hth] at htypeB
      have hA := htypeB ⟨e0a, he0a_lt⟩ hmem0a.2
      have hB := htypeB ⟨e0b, he0b_lt⟩ hmem0b.2
      dsimp only at hA hB
      have hA_not01 : M.edgeU e0a ≠ t01.1.1 ∧ M.edgeV e0a ≠ t01.1.1 := by
        constructor <;> intro heq <;> apply hnotS4 <;> simp only [S4, mem_filter, mem_univ, true_and]
        · exact ⟨⟨e0a, he0a_lt⟩, hmem0a.2, Or.inl heq⟩
        · exact ⟨⟨e0a, he0a_lt⟩, hmem0a.2, Or.inr heq⟩
      have hB_not01 : M.edgeU e0b ≠ t01.1.1 ∧ M.edgeV e0b ≠ t01.1.1 := by
        constructor <;> intro heq <;> apply hnotS4 <;> simp only [S4, mem_filter, mem_univ, true_and]
        · exact ⟨⟨e0b, he0b_lt⟩, hmem0b.2, Or.inl heq⟩
        · exact ⟨⟨e0b, he0b_lt⟩, hmem0b.2, Or.inr heq⟩
      have hd0 := hB2.2.1 0 e0a he0a_lt e0b he0b_lt he0ne hmem0a.2 hmem0b.2
      unfold M.edgesDisj at hd0
      simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_decide, decide_eq_false_iff_not] at hd0
      rcases hA with hA | hA | hA | hA <;> rcases hB with hB | hB | hB | hB <;> omega
  have hS01_at_le2 : ∀ u : Fin 6, (S01.filter fun t => t.1 = u).card ≤ 2 := by
    intro u
    have hinj : Set.InjOn (fun t : Fin 6 × Fin 3 × Fin 3 => t.2.2) ((S01.filter fun t => t.1 = u) : Set _) := by
      intro a ha b hb heq; by_contra hne
      have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
      exact (hS.2 a (mem_filter.mp ha'.1).1 b (mem_filter.mp hb'.1).1 hne).1 ⟨ha'.2.trans hb'.2.symm, Or.inr heq⟩
    have hsub : (S01.filter fun t => t.1 = u).image (fun t => t.2.2) ⊆ ({0, 1} : Finset (Fin 3)) := by
      intro c hc; obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
      have hne2 := (mem_filter.mp (mem_filter.mp ht).1).2
      generalize hc' : t.2.2 = c' at hne2 ⊢; fin_cases c' <;> simp_all
    calc (S01.filter fun t => t.1 = u).card
        = ((S01.filter fun t => t.1 = u).image (fun t => t.2.2)).card := (card_image_of_injOn hinj).symm
      _ ≤ ({0, 1} : Finset (Fin 3)).card := card_le_card hsub
      _ = 2 := card_pair (by decide)
  have hS01_at_fixed_ci : ∀ u : Fin 6, ∀ a : Fin 3,
      (∀ t ∈ S01.filter fun t => t.1 = u, t.2.1 = a) → (S01.filter fun t => t.1 = u).card ≤ 1 := by
    intro u a hfix
    rw [card_le_one]
    intro t1 ht1 t2 ht2; by_contra hne
    have h1 := mem_filter.mp ht1; have h2 := mem_filter.mp ht2
    exact (hS.2 t1 (mem_filter.mp h1.1).1 t2 (mem_filter.mp h2.1).1 hne).1
      ⟨h1.2.trans h2.2.symm, Or.inl ((hfix t1 ht1).trans (hfix t2 ht2).symm)⟩
  have hS01_split : S01.card = (S01.filter fun t => t.1 = u4).card + (S01.filter fun t => t.1 = u5).card := by
    have heq : S01 = (S01.filter fun t => t.1 = u4) ∪ (S01.filter fun t => t.1 = u5) := by
      ext t; simp only [mem_union, mem_filter]
      constructor
      · intro ht; rcases hS01_u t ht with h | h <;> simp [ht, h]
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    conv_lhs => rw [heq]
    rw [card_union_of_disjoint]
    rw [disjoint_left]; intro t h1 h2
    exact hu45 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hS2_inj_u : Set.InjOn (fun t : Fin 6 × Fin 3 × Fin 3 => t.1) (S2 : Set _) := by
    intro a ha b hb heq; by_contra hne
    exact (hS.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne).1
      ⟨heq, Or.inr ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)⟩
  have hS2_inj_ci : Set.InjOn (fun t : Fin 6 × Fin 3 × Fin 3 => t.2.1) (S2 : Set _) := by
    intro a ha b hb heq; by_contra hne
    exact (hS.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne).2.1
      ⟨heq, (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm⟩
  have hS2_le3 : S2.card ≤ 3 := by
    calc S2.card = (S2.image (fun t => t.2.1)).card := (card_image_of_injOn hS2_inj_ci).symm
      _ ≤ (univ : Finset (Fin 3)).card := card_le_card (subset_univ _)
      _ = 3 := by simp
  have hS4_hit : (∃ t ∈ S, t.2.2 = 2 ∧
      ∃ e : Fin 15, M.bitSet (M.infC0 p2) e.1 = true ∧ (M.edgeU e.1 = t.1.1 ∨ M.edgeV e.1 = t.1.1)) → S.card ≤ 3 := by
    rintro ⟨t0, ht0S, ht0c, ht0S4⟩
    have ht0 : t0 ∈ S2 := mem_filter.mpr ⟨ht0S, ht0c⟩
    have ht0_in_S4 : t0.1 ∈ S4 := mem_filter.mpr ⟨mem_univ _, ht0S4⟩
    have ht0_ne_u4 : t0.1 ≠ u4 := fun h => by
      have : u4 ∈ Uout := hUout_eq ▸ by simp
      exact (mem_sdiff.mp this).2 (h ▸ ht0_in_S4)
    have ht0_ne_u5 : t0.1 ≠ u5 := fun h => by
      have : u5 ∈ Uout := hUout_eq ▸ by simp
      exact (mem_sdiff.mp this).2 (h ▸ ht0_in_S4)
    have hall_ci : ∀ t ∈ S01, t.2.1 = t0.2.1 := fun t ht => by
      rcases hkey t0 ht0 t ht with hu | hc
      · rcases hS01_u t ht with h | h <;> simp_all
      · exact hc.symm
    have h4le1 : (S01.filter fun t => t.1 = u4).card ≤ 1 := hS01_at_fixed_ci u4 t0.2.1 fun t ht => hall_ci t (mem_filter.mp ht).1
    have h5le1 : (S01.filter fun t => t.1 = u5).card ≤ 1 := hS01_at_fixed_ci u5 t0.2.1 fun t ht => hall_ci t (mem_filter.mp ht).1
    by_cases h2_1 : S2.card = 1
    · omega
    · have h2_ge2 : 2 ≤ S2.card := by
        have hpos : 0 < S2.card := card_pos.mpr ⟨t0, ht0⟩; omega
      have hne_er : (S2.erase t0).Nonempty := by rw [← card_pos, card_erase_of_mem ht0]; omega
      obtain ⟨t1, ht1'⟩ := hne_er
      have ht1 : t1 ∈ S2 := mem_of_mem_erase ht1'
      have ht1ne : t1 ≠ t0 := ne_of_mem_erase ht1'
      have hci01 : t1.2.1 ≠ t0.2.1 := fun h => ht1ne (hS2_inj_ci ht1 ht0 h)
      have hall_u1 : ∀ t ∈ S01, t.1 = t1.1 := fun t ht => by
        rcases hkey t1 ht1 t ht with hu | hc
        · exact hu.symm
        · exact (hci01 (hc.trans (hall_ci t ht))).elim
      by_cases h2_2 : S2.card = 2
      · by_cases h14 : t1.1 = u4
        · have h5_0 : (S01.filter fun t => t.1 = u5).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]; intro t ht htu5
            exact hu45 (h14.symm.trans ((hall_u1 t ht).symm.trans htu5))
          omega
        · have h4_0 : (S01.filter fun t => t.1 = u4).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]; intro t ht htu4
            exact h14 ((hall_u1 t ht).symm.trans htu4)
          omega
      · have h2_3 : S2.card = 3 := by omega
        obtain ⟨t2, ht2, ht2ne0, ht2ne1⟩ : ∃ t2 ∈ S2, t2 ≠ t0 ∧ t2 ≠ t1 := by
          have hsub : ((S2.erase t0).erase t1).Nonempty := by
            rw [← card_pos, card_erase_of_mem (mem_erase.mpr ⟨ht1ne, ht1⟩), card_erase_of_mem ht0]; omega
          obtain ⟨x, hx⟩ := hsub
          exact ⟨x, mem_of_mem_erase (mem_of_mem_erase hx), ne_of_mem_erase (mem_of_mem_erase hx), ne_of_mem_erase hx⟩
        have hci02 : t2.2.1 ≠ t0.2.1 := fun h => ht2ne0 (hS2_inj_ci ht2 ht0 h)
        have hu12 : t1.1 ≠ t2.1 := fun h => ht2ne1 (hS2_inj_u ht1 ht2 h).symm
        have hS01_0 : S01.card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro t ht
          have h1 := hall_u1 t ht
          rcases hkey t2 ht2 t ht with hu | hc
          · exact hu12 (h1.symm.trans hu.symm)
          · exact hci02 (hc.trans (hall_ci t ht))
        omega
  refine ⟨?_, hS4_hit⟩
  by_cases hhit : ∃ t ∈ S, t.2.2 = 2 ∧
      ∃ e : Fin 15, M.bitSet (M.infC0 p2) e.1 = true ∧ (M.edgeU e.1 = t.1.1 ∨ M.edgeV e.1 = t.1.1)
  · exact le_trans (hS4_hit hhit) (by omega)
  · have hS2_u : ∀ t ∈ S2, t.1 = u4 ∨ t.1 = u5 := fun t ht => by
      have hnotS4 : t.1 ∉ S4 := fun hin => hhit ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2, (mem_filter.mp hin).2⟩
      have hinU : t.1 ∈ Uout := mem_sdiff.mpr ⟨mem_univ _, hnotS4⟩
      rw [hUout_eq, mem_insert, mem_singleton] at hinU; exact hinU
    have hS2_le2 : S2.card ≤ 2 := by
      have hsub : S2.image Prod.fst ⊆ ({u4, u5} : Finset (Fin 6)) := by
        intro u hu; obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
        rw [mem_insert, mem_singleton]; exact hS2_u t ht
      calc S2.card = (S2.image Prod.fst).card := (card_image_of_injOn hS2_inj_u).symm
        _ ≤ ({u4, u5} : Finset (Fin 6)).card := card_le_card hsub
        _ = 2 := card_pair hu45
    have h4le2 := hS01_at_le2 u4; have h5le2 := hS01_at_le2 u5
    have h2_cases : S2.card = 0 ∨ S2.card = 1 ∨ S2.card = 2 := by omega
    rcases h2_cases with hc0 | hc1 | hc2
    · omega
    · obtain ⟨t0, ht0_eq⟩ := card_eq_one.mp hc1
      have ht0 : t0 ∈ S2 := ht0_eq ▸ by simp
      rcases hS2_u t0 ht0 with hu | hu
      · have h5le1 : (S01.filter fun t => t.1 = u5).card ≤ 1 := hS01_at_fixed_ci u5 t0.2.1 fun t ht => by
          rcases hkey t0 ht0 t (mem_filter.mp ht).1 with heq | hci
          · exact (hu45 (hu.symm.trans (heq.trans (mem_filter.mp ht).2))).elim
          · exact hci.symm
        omega
      · have h4le1 : (S01.filter fun t => t.1 = u4).card ≤ 1 := hS01_at_fixed_ci u4 t0.2.1 fun t ht => by
          rcases hkey t0 ht0 t (mem_filter.mp ht).1 with heq | hci
          · exact (hu45 (((mem_filter.mp ht).2).symm.trans (heq.symm.trans hu))).elim
          · exact hci.symm
        omega
    · obtain ⟨tA, tB, hAB, ht_eq⟩ := card_eq_two.mp hc2
      have htA : tA ∈ S2 := ht_eq ▸ by simp
      have htB : tB ∈ S2 := ht_eq ▸ by simp
      have huAB : tA.1 ≠ tB.1 := fun h => hAB (hS2_inj_u htA htB h)
      have h45 : (tA.1 = u4 ∧ tB.1 = u5) ∨ (tA.1 = u5 ∧ tB.1 = u4) := by
        rcases hS2_u tA htA with h1 | h1 <;> rcases hS2_u tB htB with h2 | h2
        · exact (huAB (h1.trans h2.symm)).elim
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact (huAB (h1.trans h2.symm)).elim
      have hpair_le : ∀ x y : Fin 6 × Fin 3 × Fin 3, x ∈ S2 → y ∈ S2 → x.1 = u4 → y.1 = u5 → S.card ≤ 4 := by
        intro x y hx hy hxu hyu
        have h4le1 : (S01.filter fun t => t.1 = u4).card ≤ 1 := hS01_at_fixed_ci u4 y.2.1 fun t ht => by
          rcases hkey y hy t (mem_filter.mp ht).1 with heq | hci
          · exact (hu45 (((mem_filter.mp ht).2).symm.trans (heq.symm.trans hyu))).elim
          · exact hci.symm
        have h5le1 : (S01.filter fun t => t.1 = u5).card ≤ 1 := hS01_at_fixed_ci u5 x.2.1 fun t ht => by
          rcases hkey x hx t (mem_filter.mp ht).1 with heq | hci
          · exact (hu45 (hxu.symm.trans (heq.trans (mem_filter.mp ht).2))).elim
          · exact hci.symm
        omega
      rcases h45 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpair_le tA tB htA htB h1 h2
      · exact hpair_le tB tA htB htA h2 h1

-- Fractional clique cover & orbitCert soundness
private def vIdx (t : Fin 6 × Fin 3 × Fin 3) : ℕ := 9 * t.1.1 + 3 * t.2.1.1 + t.2.2.1

private lemma vIdx_lt54 (t : Fin 6 × Fin 3 × Fin 3) : vIdx t < 54 := by
  unfold vIdx; omega

private lemma vIdx_decomp (t : Fin 6 × Fin 3 × Fin 3) :
    vIdx t / 9 = t.1.1 ∧ (vIdx t / 3) % 3 = t.2.1.1 ∧ vIdx t % 3 = t.2.2.1 := by
  unfold vIdx; omega

private lemma isConflictGMP_sound {m1 m2 : ℕ} (hm1 : M.isValidMask m1 = true) (hm2 : M.isValidMask m2 = true)
    {t1 t2 : Fin 6 × Fin 3 × Fin 3} (hnc : T1NoConflict m1 m2 t1 t2) :
    let p1 := M.getInfoPacked (M.maskToId m1); let p2 := M.getInfoPacked (M.maskToId m2)
    M.isConflictGMP (M.edgesOfColor p1 0) (M.edgesOfColor p1 1) (M.edgesOfColor p1 2)
      (M.edgesOfColor p2 0) (M.edgesOfColor p2 1) (M.edgesOfColor p2 2) (vIdx t1) (vIdx t2) = false := by
  set p1 := M.getInfoPacked (M.maskToId m1); set p2 := M.getInfoPacked (M.maskToId m2)
  unfold M.isConflictGMP
  simp only [nat_div_eq, nat_mod_eq, nat_add_eq, nat_sub_eq,
    (vIdx_decomp t1).1, (vIdx_decomp t1).2.1, (vIdx_decomp t1).2.2,
    (vIdx_decomp t2).1, (vIdx_decomp t2).2.1, (vIdx_decomp t2).2.2]
  have h1 : ¬ (t1.1.1 = t2.1.1 ∧ (t1.2.1.1 = t2.2.1.1 ∨ t1.2.2.1 = t2.2.2.1)) := fun ⟨hu, hc⟩ =>
    hnc.1 ⟨Fin.ext hu, hc.imp Fin.ext Fin.ext⟩
  have h2 : ¬ (t1.2.1.1 = t2.2.1.1 ∧ t1.2.2.1 = t2.2.2.1) := fun ⟨hc1, hc2⟩ =>
    hnc.2.1 ⟨Fin.ext hc1, Fin.ext hc2⟩
  have hc1f : ((Nat.beq t1.1.1 t2.1.1 && (Nat.beq t1.2.1.1 t2.2.1.1 || Nat.beq t1.2.2.1 t2.2.2.1)) ||
      (Nat.beq t1.2.1.1 t2.2.1.1 && Nat.beq t1.2.2.1 t2.2.2.1)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, nat_beq_eq_decide, decide_eq_false_iff_not]
    tauto
  simp only [hc1f, Bool.false_eq_true, ite_false]
  by_cases hsame : (Nat.beq t1.1.1 t2.1.1 || Nat.beq t1.2.1.1 t2.2.1.1 || Nat.beq t1.2.2.1 t2.2.2.1) = true
  · simp [hsame]
  · have hsf := bool_eq_false_of_not_eq_true hsame
    simp only [hsf, Bool.false_eq_true, ite_false]
    simp only [Bool.or_eq_false_iff, nat_beq_eq_decide, decide_eq_false_iff_not] at hsf
    have hu : t1.1 ≠ t2.1 := fun h => hsf.1.1 (congrArg Fin.val h)
    have hci : t1.2.1 ≠ t2.2.1 := fun h => hsf.1.2 (congrArg Fin.val h)
    have hcj : t1.2.2 ≠ t2.2.2 := fun h => hsf.2 (congrArg Fin.val h)
    obtain ⟨h3a, h3b⟩ := hnc.2.2 hu hci hcj
    rw [Bool.or_eq_false_iff]; constructor
    · rw [← (thirdCol_spec hci).1]
      generalize hx : thirdCol t1.2.1 t2.2.1 = x at h3a ⊢
      have hbody : (M.edgesOfColor p1 x.1).any (fun e => !Nat.beq e.1 t1.1.1 && !Nat.beq e.2 t1.1.1 && !Nat.beq e.1 t2.1.1 && !Nat.beq e.2 t2.1.1) = false := by
        rw [List.any_eq_false]; rintro ⟨a, b⟩ hmem
        obtain ⟨e, hbe, rfl, rfl⟩ := (edgesOfColor_mem hm1 x a b).mp hmem
        have hhit := h3a e hbe
        simp only [nat_beq_eq_decide]
        rcases hhit with h | h | h | h <;> simp [h]
      fin_cases x <;> exact hbody
    · rw [← (thirdCol_spec hcj).1]
      generalize hx : thirdCol t1.2.2 t2.2.2 = x at h3b ⊢
      have hbody : (M.edgesOfColor p2 x.1).any (fun e => !Nat.beq e.1 t1.1.1 && !Nat.beq e.2 t1.1.1 && !Nat.beq e.1 t2.1.1 && !Nat.beq e.2 t2.1.1) = false := by
        rw [List.any_eq_false]; rintro ⟨a, b⟩ hmem
        obtain ⟨e, hbe, rfl, rfl⟩ := (edgesOfColor_mem hm2 x a b).mp hmem
        have hhit := h3b e hbe
        simp only [nat_beq_eq_decide]
        rcases hhit with h | h | h | h <;> simp [h]
      fin_cases x <;> exact hbody

private lemma checkPairsList_mem {f : ℕ → ℕ → Bool} (hsym : ∀ x y, f x y = f y x) (L : List ℕ)
    (h : M.checkPairsList f L = true) (hnd : L.Nodup) {x y : ℕ} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
    f x y = true := by
  induction L with
  | nil => simp at hx
  | cons a rest ih =>
    unfold M.checkPairsList at h; simp only [Bool.and_eq_true] at h
    obtain ⟨hanot, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact (hne rfl).elim
    · exact List.all_eq_true.mp h.1 y hy'
    · rw [hsym]; exact List.all_eq_true.mp h.1 x hx'
    · exact ih h.2 hnd' hx' hy'

private lemma mask54BitsGo_spec (k cur idx : ℕ) (acc : List ℕ)
    (hacc : ∀ y ∈ acc, y < idx) (hnd : acc.Nodup) :
    (M.mask54BitsGo k cur idx acc).Nodup ∧
    ∀ x, x ∈ M.mask54BitsGo k cur idx acc ↔ x ∈ acc ∨ ∃ j < k, M.bitSet cur j = true ∧ x = idx + j := by
  induction k generalizing cur idx acc with
  | zero => simp [M.mask54BitsGo, hnd]
  | succ k ih =>
    unfold M.mask54BitsGo; simp only [nat_div_eq, nat_mod_eq, nat_add_eq, nat_beq_eq_decide]
    have hmod : cur % 2 = 0 ∨ cur % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · rw [h0]; simp only [show decide (0 = 1) = false by decide, Bool.false_eq_true, ite_false]
      obtain ⟨hnd', hmem⟩ := ih (cur / 2) (idx + 1) acc (fun y hy => by have := hacc y hy; omega) hnd
      have hb0 : M.bitSet cur 0 = false := by rw [bitSet_eq_testBit, Nat.testBit_zero]; simp [h0]
      refine ⟨hnd', fun x => ?_⟩
      rw [hmem x]; constructor
      · rintro (ha | ⟨j, hj, hbj, rfl⟩)
        · exact Or.inl ha
        · right; refine ⟨j + 1, by omega, ?_, by omega⟩
          simpa [bitSet_eq_testBit, Nat.testBit_succ] using hbj
      · rintro (ha | ⟨j, hj, hbj, rfl⟩)
        · exact Or.inl ha
        · cases j with
          | zero => rw [hb0] at hbj; contradiction
          | succ j' => right; refine ⟨j', by omega, ?_, by omega⟩; simpa [bitSet_eq_testBit, Nat.testBit_succ] using hbj
    · rw [h1]; simp only [decide_true, ite_true]
      have hnot : idx ∉ acc := fun hm => by have := hacc idx hm; omega
      have hnd1 : (idx :: acc).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
      have hacc1 : ∀ y ∈ idx :: acc, y < idx + 1 := fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · have := hacc y hy'; omega
      obtain ⟨hnd', hmem⟩ := ih (cur / 2) (idx + 1) (idx :: acc) hacc1 hnd1
      have hb0 : M.bitSet cur 0 = true := by rw [bitSet_eq_testBit, Nat.testBit_zero]; simp [h1]
      refine ⟨hnd', fun x => ?_⟩
      rw [hmem x]; simp only [List.mem_cons]
      constructor
      · rintro ((rfl | ha) | ⟨j, hj, hbj, rfl⟩)
        · right; exact ⟨0, Nat.succ_pos k, hb0, by omega⟩
        · exact Or.inl ha
        · right; refine ⟨j + 1, by omega, ?_, by omega⟩
          simpa [bitSet_eq_testBit, Nat.testBit_succ] using hbj
      · rintro (ha | ⟨j, hj, hbj, rfl⟩)
        · exact Or.inl (Or.inr ha)
        · cases j with
          | zero => exact Or.inl (Or.inl (by omega))
          | succ j' => right; refine ⟨j', by omega, ?_, by omega⟩; simpa [bitSet_eq_testBit, Nat.testBit_succ] using hbj

private lemma checkCovDisjAtU_sound {m1 m2 : ℕ} (hm1 : M.isValidMask m1 = true) (hm2 : M.isValidMask m2 = true)
    {needCov : Bool} {D : ℕ} {cls : List (ℕ × ℕ)} {dm : ℕ} {u : Fin 6}
    (h : M.checkCovDisjAtU (M.edgesOfColor (M.getInfoPacked (M.maskToId m1)) 0)
      (M.edgesOfColor (M.getInfoPacked (M.maskToId m1)) 1) (M.edgesOfColor (M.getInfoPacked (M.maskToId m1)) 2)
      (M.edgesOfColor (M.getInfoPacked (M.maskToId m2)) 0) (M.edgesOfColor (M.getInfoPacked (M.maskToId m2)) 1)
      (M.edgesOfColor (M.getInfoPacked (M.maskToId m2)) 2) needCov D cls dm u.1 = true)
    {ci cj : Fin 3} (hall : T1Allowed m1 m2 u ci cj) :
    M.bitSet dm u.1 = false ∧
    (needCov = true → D ≤ cls.foldl (fun acc (cm, w) => if M.bitSet cm (vIdx (u, ci, cj)) then acc + w else acc) 0) := by
  set p1 := M.getInfoPacked (M.maskToId m1); set p2 := M.getInfoPacked (M.maskToId m2)
  have hnot_u : ∀ m (hm : M.isValidMask m = true) (c : Fin 3),
      (¬ ∃ e : Fin 15, M.bitSet (M.colorMask (M.getInfoPacked (M.maskToId m)) c.1) e.1 = true ∧ (M.edgeU e.1 = u.1 ∨ M.edgeV e.1 = u.1)) →
      M.usesUInList u.1 (M.edgesOfColor (M.getInfoPacked (M.maskToId m)) c.1) = false := fun m hm c hno => by
    cases hb : M.usesUInList u.1 (M.edgesOfColor (M.getInfoPacked (M.maskToId m)) c.1)
    · rfl
    · exact (hno ((usesUInList_edgesOfColor_iff hm c u.1).mp hb)).elim
  have h1f : M.usesUInList u.1 (M.edgesOfColor p1 ci.1) = false := hnot_u m1 hm1 ci hall.1
  have h2f : M.usesUInList u.1 (M.edgesOfColor p2 cj.1) = false := hnot_u m2 hm2 cj hall.2.1
  have hno_disj : ∀ (c1a c1b c2a c2b : Fin 3), c1a ≠ ci → c1b ≠ ci → c2a ≠ cj → c2b ≠ cj →
      M.anyDisjPairs (M.filterAvoidU u.1 (M.edgesOfColor p1 c1a.1) ++ M.filterAvoidU u.1 (M.edgesOfColor p1 c1b.1))
        (M.filterAvoidU u.1 (M.edgesOfColor p2 c2a.1) ++ M.filterAvoidU u.1 (M.edgesOfColor p2 c2b.1)) = false := by
    intro c1a c1b c2a c2b ha1 hb1 ha2 hb2
    cases hd : M.anyDisjPairs (M.filterAvoidU u.1 (M.edgesOfColor p1 c1a.1) ++ M.filterAvoidU u.1 (M.edgesOfColor p1 c1b.1))
        (M.filterAvoidU u.1 (M.edgesOfColor p2 c2a.1) ++ M.filterAvoidU u.1 (M.edgesOfColor p2 c2b.1))
    · rfl
    · obtain ⟨⟨a1, b1⟩, hmem1, ⟨a2, b2⟩, hmem2, d1, d2, d3, d4⟩ := (anyDisjPairs_iff ..).mp hd
      simp only [List.mem_append, filterAvoidU_mem] at hmem1 hmem2
      have hex1 : ∃ c1 : Fin 3, c1 ≠ ci ∧ ∃ e1 : Fin 15, M.bitSet (M.colorMask p1 c1.1) e1.1 = true ∧
          a1 = M.edgeU e1.1 ∧ b1 = M.edgeV e1.1 ∧ a1 ≠ u.1 ∧ b1 ≠ u.1 := by
        rcases hmem1 with ⟨h1, hu1, hv1⟩ | ⟨h1, hu1, hv1⟩
        · obtain ⟨e1, hbe1, rfl, rfl⟩ := (edgesOfColor_mem hm1 c1a a1 b1).mp h1
          exact ⟨c1a, ha1, e1, hbe1, rfl, rfl, hu1, hv1⟩
        · obtain ⟨e1, hbe1, rfl, rfl⟩ := (edgesOfColor_mem hm1 c1b a1 b1).mp h1
          exact ⟨c1b, hb1, e1, hbe1, rfl, rfl, hu1, hv1⟩
      have hex2 : ∃ c2 : Fin 3, c2 ≠ cj ∧ ∃ e2 : Fin 15, M.bitSet (M.colorMask p2 c2.1) e2.1 = true ∧
          a2 = M.edgeU e2.1 ∧ b2 = M.edgeV e2.1 ∧ a2 ≠ u.1 ∧ b2 ≠ u.1 := by
        rcases hmem2 with ⟨h2, hu2, hv2⟩ | ⟨h2, hu2, hv2⟩
        · obtain ⟨e2, hbe2, rfl, rfl⟩ := (edgesOfColor_mem hm2 c2a a2 b2).mp h2
          exact ⟨c2a, ha2, e2, hbe2, rfl, rfl, hu2, hv2⟩
        · obtain ⟨e2, hbe2, rfl, rfl⟩ := (edgesOfColor_mem hm2 c2b a2 b2).mp h2
          exact ⟨c2b, hb2, e2, hbe2, rfl, rfl, hu2, hv2⟩
      obtain ⟨c1, hc1, e1, hbe1, rfl, rfl, hu1, hv1⟩ := hex1
      obtain ⟨c2, hc2, e2, hbe2, rfl, rfl, hu2, hv2⟩ := hex2
      have hde : M.edgesDisj e1.1 e2.1 = true := by
        unfold M.edgesDisj; simp [nat_beq_eq_decide, d1, d2, d3, d4]
      exact (hall.2.2 ⟨c1, hc1, e1, hbe1, hu1, hv1, c2, hc2, e2, hbe2, hu2, hv2, hde⟩).elim
  unfold M.checkCovDisjAtU at h
  simp only [Bool.and_eq_true] at h
  have hcell : (if M.bitSet dm u.1 = true then false else if needCov = true then M.checkCovOneV D cls (9 * u.1 + 3 * ci.1 + cj.1) else true) = true := by
    fin_cases ci <;> fin_cases cj
    · have h00 := h.1.1.1.1.1.1.1.1
      have hnd := hno_disj 1 2 1 2 (by decide) (by decide) (by decide) (by decide)
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h1f h2f hnd
      simp only [h1f, h2f, hnd, Bool.or_false, Bool.false_or, nat_mul_eq, nat_add_eq] at h00
      simpa using h00
    · have h01 := h.1.1.1.1.1.1.1.2
      have hnd := hno_disj 1 2 0 2 (by decide) (by decide) (by decide) (by decide)
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h1f h2f hnd
      simp only [h1f, h2f, hnd, Bool.or_false, Bool.false_or, nat_mul_eq, nat_add_eq] at h01
      simpa using h01
    · have h02 := h.1.1.1.1.1.1.2
      have hnd := hno_disj 1 2 0 1 (by decide) (by decide) (by decide) (by decide)
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h1f h2f hnd
      simp only [h1f, h2f, hnd, Bool.or_false, Bool.false_or, nat_mul_eq, nat_add_eq] at h02
      simpa using h02
    · have h10 := h.1.1.1.1.1.2
      have hnd := hno_disj 0 2 1 2 (by decide) (by decide) (by decide) (by decide)
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h1f h2f hnd
      simp only [h1f, h2f, hnd, Bool.or_false, Bool.false_or, nat_mul_eq, nat_add_eq] at h10
      simpa using h10
    · have h11 := h.1.1.1.1.2
      have hnd := hno_disj 0 2 0 2 (by decide) (by decide) (by decide) (by decide)
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h1f h2f hnd
      simp only [h1f, h2f, hnd, Bool.or_false, Bool.false_or, nat_mul_eq, nat_add_eq] at h11
      simpa using h11
    · have h12 := h.1.1.1.2
      have hnd := hno_disj 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h1f h2f hnd
      simp only [h1f, h2f, hnd, Bool.or_false, Bool.false_or, nat_mul_eq, nat_add_eq] at h12
      simpa using h12
    · have h20 := h.1.1.2
      have hnd := hno_disj 0 1 1 2 (by decide) (by decide) (by decide) (by decide)
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h1f h2f hnd
      simp only [h1f, h2f, hnd, Bool.or_false, Bool.false_or, nat_mul_eq, nat_add_eq] at h20
      simpa using h20
    · have h21 := h.1.2
      have hnd := hno_disj 0 1 0 2 (by decide) (by decide) (by decide) (by decide)
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h1f h2f hnd
      simp only [h1f, h2f, hnd, Bool.or_false, Bool.false_or, nat_mul_eq, nat_add_eq] at h21
      simpa using h21
    · have h22 := h.2
      have hnd := hno_disj 0 1 0 1 (by decide) (by decide) (by decide) (by decide)
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h1f h2f hnd
      simp only [h1f, h2f, hnd, Bool.or_false, Bool.false_or, nat_mul_eq, nat_add_eq] at h22
      simpa using h22
  by_cases hdm : M.bitSet dm u.1 = true
  · simp [hdm] at hcell
  · have hdmf := bool_eq_false_of_not_eq_true hdm
    refine ⟨hdmf, fun hnc => ?_⟩
    simp only [hdmf, Bool.false_eq_true, ite_false, hnc, ite_true] at hcell
    unfold M.checkCovOneV at hcell
    simp only [nat_ble_eq_decide, decide_eq_true_eq] at hcell
    exact hcell

private lemma foldl_add_shift (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (a : ℕ) :
    L.foldl (fun acc x => acc + f x) a = a + L.foldl (fun acc x => acc + f x) 0 := by
  induction L generalizing a with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (a + f hd), ih (f hd)]; omega

private lemma orbitCert_sound {m1 m2 k dm kind D : ℕ} {cls : List (ℕ × ℕ)}
    (hB1 : IsColBlock m1) (hB2 : IsColBlock m2)
    (hcert : M.checkOrbitCert m1 m2 k dm kind D cls = true) :
    (∀ u : Fin 6, M.bitSet dm u.1 = true → ∀ ci cj, ¬ T1Allowed m1 m2 u ci cj) ∧
    (∀ S, T1Valid m1 m2 S → S.card ≤ k) := by
  unfold M.checkOrbitCert at hcert
  simp only [Bool.and_eq_true] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm1, hm2⟩, hhead⟩, hu0⟩, hu1⟩, hu2⟩, hu3⟩, hu4⟩, hu5⟩ := hcert
  have hu_all : ∀ u : Fin 6, M.checkCovDisjAtU (M.edgesOfColor (M.getInfoPacked (M.maskToId m1)) 0)
      (M.edgesOfColor (M.getInfoPacked (M.maskToId m1)) 1) (M.edgesOfColor (M.getInfoPacked (M.maskToId m1)) 2)
      (M.edgesOfColor (M.getInfoPacked (M.maskToId m2)) 0) (M.edgesOfColor (M.getInfoPacked (M.maskToId m2)) 1)
      (M.edgesOfColor (M.getInfoPacked (M.maskToId m2)) 2) (Nat.beq kind 0) D cls dm u.1 = true := fun u => by
    fin_cases u; exact hu0; exact hu1; exact hu2; exact hu3; exact hu4; exact hu5
  refine ⟨fun u hdm ci cj hall => ?_, fun S hS => ?_⟩
  · have h := (checkCovDisjAtU_sound hm1 hm2 (hu_all u) hall).1
    rw [hdm] at h; contradiction
  · by_cases hk0 : kind = 0
    · have hbeq0 : Nat.beq kind 0 = true := by rw [nat_beq_eq_decide]; simp [hk0]
      simp only [hbeq0, ite_true, Bool.and_eq_true, nat_ble_eq_decide, nat_blt_eq_decide,
        nat_mul_eq, nat_add_eq, decide_eq_true_eq] at hhead
      obtain ⟨⟨hD1, hclOk⟩, htotW⟩ := hhead
      set p1 := M.getInfoPacked (M.maskToId m1); set p2 := M.getInfoPacked (M.maskToId m2)
      have hsym : ∀ v1 v2,
          M.isConflictGMP (M.edgesOfColor p1 0) (M.edgesOfColor p1 1) (M.edgesOfColor p1 2)
            (M.edgesOfColor p2 0) (M.edgesOfColor p2 1) (M.edgesOfColor p2 2) v1 v2 =
          M.isConflictGMP (M.edgesOfColor p1 0) (M.edgesOfColor p1 1) (M.edgesOfColor p1 2)
            (M.edgesOfColor p2 0) (M.edgesOfColor p2 1) (M.edgesOfColor p2 2) v2 v1 := by
        intro v1 v2; unfold M.isConflictGMP
        simp only [nat_div_eq, nat_mod_eq, nat_add_eq, nat_sub_eq, nat_beq_eq_decide]
        have hadd : ∀ a b : ℕ, a + b = b + a := add_comm
        have hswap_any : ∀ (L : List (ℕ × ℕ)),
            (L.any fun (a, b) => !decide (a = v1 / 9) && !decide (b = v1 / 9) && !decide (a = v2 / 9) && !decide (b = v2 / 9)) =
            (L.any fun (a, b) => !decide (a = v2 / 9) && !decide (b = v2 / 9) && !decide (a = v1 / 9) && !decide (b = v1 / 9)) := by
          intro L; congr 1; funext ⟨a, b⟩
          by_cases x1 : a = v1 / 9 <;> by_cases x2 : b = v1 / 9 <;> by_cases x3 : a = v2 / 9 <;> by_cases x4 : b = v2 / 9 <;>
          simp [x1, x2, x3, x4]
        by_cases hu : v1 / 9 = v2 / 9 <;> by_cases hci : v1 / 3 % 3 = v2 / 3 % 3 <;> by_cases hcj : v1 % 3 = v2 % 3
        · simp [hu, hci, hcj]
        · have hcj' : v2 % 3 ≠ v1 % 3 := fun h => hcj h.symm
          simp [hu, hci, hcj, hcj']
        · have hci' : v2 / 3 % 3 ≠ v1 / 3 % 3 := fun h => hci h.symm
          simp [hu, hci, hci', hcj]
        · have hci' : v2 / 3 % 3 ≠ v1 / 3 % 3 := fun h => hci h.symm
          have hcj' : v2 % 3 ≠ v1 % 3 := fun h => hcj h.symm
          simp [hu, hci, hci', hcj, hcj']
        · have hu' : v2 / 9 ≠ v1 / 9 := fun h => hu h.symm
          simp [hu, hu', hci, hcj]
        · have hu' : v2 / 9 ≠ v1 / 9 := fun h => hu h.symm
          have hcj' : v2 % 3 ≠ v1 % 3 := fun h => hcj h.symm
          simp [hu, hu', hci, hcj, hcj']
        · have hu' : v2 / 9 ≠ v1 / 9 := fun h => hu h.symm
          have hci' : v2 / 3 % 3 ≠ v1 / 3 % 3 := fun h => hci h.symm
          simp [hu, hu', hci, hci', hcj]
        · have hu' : v2 / 9 ≠ v1 / 9 := fun h => hu h.symm
          have hci' : v2 / 3 % 3 ≠ v1 / 3 % 3 := fun h => hci h.symm
          have hcj' : v2 % 3 ≠ v1 % 3 := fun h => hcj h.symm
          simp only [hu, hci, hcj, hu', hci', hcj', decide_false, Bool.and_false,
            Bool.or_self, Bool.false_eq_true, ite_false, hadd (v2 / 3 % 3), hadd (v2 % 3), hswap_any]
      have hclique_le1 : ∀ cw ∈ cls, (S.filter fun t => M.bitSet cw.1 (vIdx t) = true).card ≤ 1 := by
        rintro ⟨cm, w⟩ hcw
        have hcp := List.all_eq_true.mp hclOk (cm, w) hcw
        obtain ⟨hnd, hbits⟩ := mask54BitsGo_spec 54 cm 0 [] (fun _ h => by simp at h) List.nodup_nil
        rw [card_le_one]
        intro t1 ht1 t2 ht2
        by_contra hne
        have ht1S := (mem_filter.mp ht1).1; have hb1 := (mem_filter.mp ht1).2
        have ht2S := (mem_filter.mp ht2).1; have hb2 := (mem_filter.mp ht2).2
        have hmem1 : vIdx t1 ∈ M.mask54BitsGo 54 cm 0 [] := (hbits (vIdx t1)).mpr (Or.inr ⟨vIdx t1, vIdx_lt54 t1, hb1, by omega⟩)
        have hmem2 : vIdx t2 ∈ M.mask54BitsGo 54 cm 0 [] := (hbits (vIdx t2)).mpr (Or.inr ⟨vIdx t2, vIdx_lt54 t2, hb2, by omega⟩)
        have hvne : vIdx t1 ≠ vIdx t2 := fun heq => by
          have d1 := vIdx_decomp t1; have d2 := vIdx_decomp t2
          rw [heq] at d1
          exact hne (Prod.ext (Fin.ext (d1.1.symm.trans d2.1)) (Prod.ext (Fin.ext (d1.2.1.symm.trans d2.2.1)) (Fin.ext (d1.2.2.symm.trans d2.2.2))))
        have hconf := checkPairsList_mem hsym _ hcp hnd hmem1 hmem2 hvne
        have hnoconf := isConflictGMP_sound hm1 hm2 (hS.2 t1 ht1S t2 ht2S hne)
        rw [hnoconf] at hconf; contradiction
      have hsum_fold : ∀ (L : List (ℕ × ℕ)),
          (∀ cw ∈ L, (S.filter fun t => M.bitSet cw.1 (vIdx t) = true).card ≤ 1) →
          ∑ t ∈ S, L.foldl (fun acc (cm, w) => if M.bitSet cm (vIdx t) then acc + w else acc) 0 ≤
          L.foldl (fun acc p => acc + p.2) 0 := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons cw rest ih =>
          rcases cw with ⟨cm, w⟩
          intro hle
          have hhd := hle (cm, w) (List.mem_cons_self ..)
          have htl := ih fun x hx => hle x (List.mem_cons_of_mem _ hx)
          simp only [List.foldl_cons, zero_add]
          have hstep_l : ∀ t ∈ S,
              rest.foldl (fun acc (cm', w') => if M.bitSet cm' (vIdx t) then acc + w' else acc) (if M.bitSet cm (vIdx t) then w else 0) =
              (if M.bitSet cm (vIdx t) then w else 0) + rest.foldl (fun acc (cm', w') => if M.bitSet cm' (vIdx t) then acc + w' else acc) 0 := by
            intro t _
            have hfun : (fun acc (p : ℕ × ℕ) => if M.bitSet p.1 (vIdx t) = true then acc + p.2 else acc) =
                (fun acc p => acc + if M.bitSet p.1 (vIdx t) = true then p.2 else 0) := by
              funext acc p; split_ifs <;> simp
            rw [hfun]; exact foldl_add_shift rest (fun p => if M.bitSet p.1 (vIdx t) = true then p.2 else 0) _
          rw [sum_congr rfl hstep_l, sum_add_distrib, foldl_add_shift rest (fun p => p.2) w]
          have hsum_w : ∑ t ∈ S, (if M.bitSet cm (vIdx t) then w else 0) = (S.filter fun t => M.bitSet cm (vIdx t) = true).card * w := by
            rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
          rw [hsum_w]
          have hmw : (S.filter fun t => M.bitSet cm (vIdx t) = true).card * w ≤ w := by
            calc _ ≤ 1 * w := Nat.mul_le_mul_right w hhd
              _ = w := one_mul w
          omega
      have hD_le : D * S.card ≤ ∑ t ∈ S, cls.foldl (fun acc (cm, w) => if M.bitSet cm (vIdx t) then acc + w else acc) 0 := by
        calc D * S.card = ∑ _t ∈ S, D := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun t ht => (checkCovDisjAtU_sound hm1 hm2 (hu_all t.1) (hS.1 t ht)).2 hbeq0
      have hlt : D * S.card < D * (k + 1) := by
        have h1 := hsum_fold cls hclique_le1
        omega
      have hlt' : S.card < k + 1 := Nat.lt_of_mul_lt_mul_left hlt
      omega
    · have hbeq0f : Nat.beq kind 0 = false := by rw [nat_beq_eq_decide]; simp [hk0]
      simp only [hbeq0f, Bool.false_eq_true, ite_false] at hhead
      by_cases hk1 : kind = 1
      · have hbeq1 : Nat.beq kind 1 = true := by rw [nat_beq_eq_decide]; simp [hk1]
        simp only [hbeq1, ite_true, Bool.and_eq_true, Bool.or_eq_true, nat_ble_eq_decide, decide_eq_true_eq] at hhead
        obtain ⟨h4k, hc4_1 | hc4_2⟩ := hhead
        · obtain ⟨S', hSc, hS'⟩ := T1Valid_swap hS
          have hle4 := (T1Valid_C4 hB1 hc4_1 hS').1
          omega
        · have hle4 := (T1Valid_C4 hB2 hc4_2 hS).1
          omega
      · have hbeq1f : Nat.beq kind 1 = false := by rw [nat_beq_eq_decide]; simp [hk1]
        simp only [hbeq1f, Bool.false_eq_true, ite_false, nat_ble_eq_decide, decide_eq_true_eq] at hhead
        exact le_trans (T1Valid_card_le_9 hS) hhead

private lemma cap_and_disj_sound {m1 m2 : ℕ} (hB1 : IsColBlock m1) (hB2 : IsColBlock m2)
    (hdisj : M.masksDisj15 m1 m2 = true) :
    let p1 := M.getInfoPacked (M.maskToId m1)
    let p2 := M.getInfoPacked (M.maskToId m2)
    let cd := M.getCDFast (M.infInvE p1) (M.capFlatOf (M.infRi p1)) p2
    cd % 16 ≤ M.maxCapOf (M.infRi p1) ∧
    (∀ S, T1Valid m1 m2 S → S.card ≤ cd % 16) ∧
    (∀ u : Fin 6, M.isDisjAtU (M.infInvVP p1) cd u.1 = true → ∀ ci cj, ¬ T1Allowed m1 m2 u ci cj) := by
  set p1 := M.getInfoPacked (M.maskToId m1)
  set p2 := M.getInfoPacked (M.maskToId m2)
  set ri := M.infRi p1
  obtain ⟨_, _, _, _, _, _, _, hri_lt, hvp1, hinvE1, hrep1, _⟩ := validInfo_fields hB1.1
  obtain ⟨_, _, _, _, _, _, hes2, _, _, _, _, _⟩ := validInfo_fields hB2.1
  obtain ⟨h1_es2, _, _, _⟩ := esMatchesMaskGo_edges m2 _ _ 0 hes2
  have hm2'_eq : M.applyEPermPackedGo (M.infInvE p1) (M.infSz p2) (M.infEs p2) 0 = M.applyVPMask (M.infInvVP p1) p2 :=
    applyEPermPackedGo_eq_applyVPEsGo hinvE1 h1_es2
  set m2' := M.applyVPMask (M.infInvVP p1) p2
  have hcd_eq : M.getCDFast (M.infInvE p1) (M.capFlatOf ri) p2 = M.cdByFlatId (M.capFlatOf ri) (M.maskToId m2') := by
    unfold M.getCDFast; rw [hm2'_eq]
  obtain ⟨hB1', _⟩ := IsColBlock_perm hvp1 hB1
  obtain ⟨hB2', _⟩ := IsColBlock_perm hvp1 hB2
  rw [hrep1] at hB1'
  have hdisj' : M.masksDisj15 (M.repOf ri) m2' = true := by
    rw [masksDisj15_iff]; intro e' he'
    by_contra h
    have hb12 : M.bitSet (M.repOf ri) e' = true ∧ M.bitSet m2' e' = true := by
      revert h; cases M.bitSet (M.repOf ri) e' <;> cases M.bitSet m2' e' <;> simp
    rw [← hrep1, applyVPMask_bitSet hvp1 hB1.1 e'] at hb12
    rw [applyVPMask_bitSet hvp1 hB2.1 e'] at hb12
    obtain ⟨⟨e1, he1, hbe1, hm1e⟩, ⟨e2, he2, hbe2, hm2e⟩⟩ := hb12
    have heq := perm6_edge_inj hvp1 he1 he2 (hm1e.trans hm2e.symm)
    subst heq
    have hd := (masksDisj15_iff m1 m2).mp hdisj e1 he1
    rw [hbe1, hbe2] at hd; simp at hd
  have hB2'_m : IsColBlock m2' := hB2'
  obtain ⟨wit, hchk⟩ := capEntry_of_disj hri_lt hB2'_m.1 hdisj'
  set id2 := M.maskToId m2'
  have hid2_lt : id2 < 1024 := by
    have := (validInfo_fields hB2'_m.1).1; omega
  unfold M.checkCapEntry at hchk
  simp only [nat_mod_eq, nat_div_eq, nat_ble_eq_decide, nat_blt_eq_decide, nat_beq_eq_decide] at hchk
  have hmod_e : (id2 + 1024 * wit) % 1024 = id2 := by omega
  have hdiv_e : (id2 + 1024 * wit) / 1024 = wit := by omega
  simp only [hmod_e, hdiv_e, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hoidx_lt, hcap_mc⟩, hvp2⟩, hck_cap⟩, hmap_pair⟩, hdm_ok⟩ := hchk
  set cd := M.cdByFlatId (M.capFlatOf ri) id2
  dsimp only
  rw [show M.getCDFast (M.infInvE p1) (M.capFlatOf (M.infRi p1)) p2 = cd from hcd_eq]
  obtain ⟨om1, om2, ok, odm, okind, oD, ocls, _, hocert, hom1, hom2, hok, hodm⟩ := orbitCert_at_idx hoidx_lt
  rw [hok] at hck_cap; rw [hom1, hom2] at hmap_pair; rw [hodm] at hdm_ok
  set vp2 := (wit / 2) % 262144
  have hvp2_perm : M.isPerm6 vp2 = true := hvp2
  obtain ⟨hP1_allow, hP1_val⟩ := T1Valid_perm hvp1 hB1 hB2 hrep1 rfl
  refine ⟨hcap_mc, ?_, ?_⟩
  · intro S hS
    obtain ⟨S1, hS1c, hS1⟩ := hP1_val S hS
    by_cases hsw : wit % 2 = 0
    · simp only [hsw, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hmap_pair
      obtain ⟨hB_om1, _⟩ := IsColBlock_perm hvp2_perm hB1'; rw [hmap_pair.1] at hB_om1
      obtain ⟨hB_om2, _⟩ := IsColBlock_perm hvp2_perm hB2'; rw [hmap_pair.2] at hB_om2
      obtain ⟨S2, hS2c, hS2⟩ := (T1Valid_perm hvp2_perm hB1' hB2' hmap_pair.1 hmap_pair.2).2 S1 hS1
      have hle := (orbitCert_sound hB_om1 hB_om2 hocert).2 S2 hS2
      omega
    · simp only [hsw, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hmap_pair
      obtain ⟨hB_om1, _⟩ := IsColBlock_perm hvp2_perm hB2'; rw [hmap_pair.1] at hB_om1
      obtain ⟨hB_om2, _⟩ := IsColBlock_perm hvp2_perm hB1'; rw [hmap_pair.2] at hB_om2
      obtain ⟨S1s, hS1sc, hS1s⟩ := T1Valid_swap hS1
      obtain ⟨S2, hS2c, hS2⟩ := (T1Valid_perm hvp2_perm hB2' hB1' hmap_pair.1 hmap_pair.2).2 S1s hS1s
      have hle := (orbitCert_sound hB_om1 hB_om2 hocert).2 S2 hS2
      omega
  · intro u hdisj_u ci cj hall
    unfold M.isDisjAtU at hdisj_u; simp only [nat_div_eq] at hdisj_u
    have hdm_ne0 : cd / 16 ≠ 0 := fun h0 => by rw [h0, bitSet_zero] at hdisj_u; contradiction
    simp only [hdm_ne0, decide_false, Bool.false_eq_true, ite_false] at hdm_ok
    have hdm_u : ∀ k, M.dmMatchesVP vp2 (cd / 16) odm k = true → ∀ v < k, M.bitSet (cd / 16) v = true → M.bitSet odm (M.vpApply vp2 v) = true := by
      intro k
      induction k with
      | zero => intro _ _ hv; omega
      | succ k ih =>
        unfold M.dmMatchesVP; intro h v hv hbv
        by_cases hc : (!(M.bitSet (cd / 16) k) || M.bitSet odm (M.vpApply vp2 k)) = true
        · simp only [hc, ite_true] at h
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
          · exact ih h v hlt hbv
          · simp only [hbv, Bool.not_true, Bool.false_or] at hc; exact hc
        · have hcf := bool_eq_false_of_not_eq_true hc; simp [hcf] at h
    set u1 := E19N21STS21.perm6Of (M.infInvVP p1) hvp1 u
    have hdm_orb : M.bitSet odm (M.vpApply vp2 u1.1) = true := hdm_u 6 hdm_ok u1.1 u1.2 hdisj_u
    obtain ⟨ci1, cj1, hall1⟩ := hP1_allow u ci cj hall
    by_cases hsw : wit % 2 = 0
    · simp only [hsw, decide_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hmap_pair
      obtain ⟨hB_om1, _⟩ := IsColBlock_perm hvp2_perm hB1'; rw [hmap_pair.1] at hB_om1
      obtain ⟨hB_om2, _⟩ := IsColBlock_perm hvp2_perm hB2'; rw [hmap_pair.2] at hB_om2
      obtain ⟨ci2, cj2, hall2⟩ := (T1Valid_perm hvp2_perm hB1' hB2' hmap_pair.1 hmap_pair.2).1 u1 ci1 cj1 hall1
      exact (orbitCert_sound hB_om1 hB_om2 hocert).1 (E19N21STS21.perm6Of vp2 hvp2_perm u1) hdm_orb ci2 cj2 hall2
    · simp only [hsw, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hmap_pair
      obtain ⟨hB_om1, _⟩ := IsColBlock_perm hvp2_perm hB2'; rw [hmap_pair.1] at hB_om1
      obtain ⟨hB_om2, _⟩ := IsColBlock_perm hvp2_perm hB1'; rw [hmap_pair.2] at hB_om2
      obtain ⟨ci2, cj2, hall2⟩ := (T1Valid_perm hvp2_perm hB2' hB1' hmap_pair.1 hmap_pair.2).1 u1 cj1 ci1 (T1Allowed_swap hall1)
      exact (orbitCert_sound hB_om1 hB_om2 hocert).1 (E19N21STS21.perm6Of vp2 hvp2_perm u1) hdm_orb ci2 cj2 hall2

-- Section 3: FiveBlockCfg, refutation soundness (Farkas, indep6, Hall, 00555), scanRem3, and exists_m6_sts21

private structure FiveBlockCfg where
  m : Fin 5 → ℕ
  hB : ∀ i, IsColBlock (m i)
  hdisj : ∀ i j, i ≠ j → E19N21STS21.M.masksDisj15 (m i) (m j) = true
  hpart : ∀ e < 15, ∃ i : Fin 5, E19N21STS21.M.bitSet (m i) e = true
  hasT1 : Fin 6 → Fin 5 → Fin 3 → Fin 5 → Fin 3 → Prop
  hsym : ∀ u i ci j cj, hasT1 u i ci j cj ↔ hasT1 u j cj i ci
  hne_blk : ∀ u i ci j cj, hasT1 u i ci j cj → i ≠ j
  hT1_valid : ∀ i j, i ≠ j →
    T1Valid (m i) (m j) (univ.filter fun t : Fin 6 × Fin 3 × Fin 3 => hasT1 t.1 i t.2.1 j t.2.2)
  hpm_exist : ∀ u : Fin 6, ∀ i : Fin 5, ∀ ci : Fin 3,
    (¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (m i))) ci.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1)) →
    ∃! p : Fin 5 × Fin 3, hasT1 u i ci p.1 p.2
  hpm_none : ∀ u : Fin 6, ∀ i : Fin 5, ∀ ci : Fin 3,
    (∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (m i))) ci.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1)) →
    ∀ j cj, ¬ hasT1 u i ci j cj

private noncomputable def FiveBlockCfg.T1Set (cfg : FiveBlockCfg) (i j : Fin 5) : Finset (Fin 6 × Fin 3 × Fin 3) :=
  univ.filter fun t => cfg.hasT1 t.1 i t.2.1 j t.2.2

private def FiveBlockCfg.p (cfg : FiveBlockCfg) (i : Fin 5) : ℕ :=
  E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (cfg.m i))

private lemma FiveBlockCfg.T1Set_card_symm (cfg : FiveBlockCfg) (i j : Fin 5) :
    (cfg.T1Set i j).card = (cfg.T1Set j i).card := by
  let f : Fin 6 × Fin 3 × Fin 3 → Fin 6 × Fin 3 × Fin 3 := fun t => (t.1, t.2.2, t.2.1)
  have hf : Function.Injective f := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
    simp only [f, Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
  have himg : (cfg.T1Set i j).image f = cfg.T1Set j i := by
    ext ⟨u, cj, ci⟩; simp only [mem_image, FiveBlockCfg.T1Set, mem_filter, mem_univ, true_and, f]
    constructor
    · rintro ⟨⟨u', ci', cj'⟩, h, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact (cfg.hsym u' i ci' j cj').mp h
    · intro h; exact ⟨(u, ci, cj), (cfg.hsym u i ci j cj).mpr h, rfl⟩
  rw [← himg, card_image_of_injective _ hf]

private lemma FiveBlockCfg.avail_u_card (cfg : FiveBlockCfg) (i : Fin 5) :
    ((univ : Finset (Fin 6 × Fin 3)).filter fun uc =>
      ¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p i) uc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = uc.1.1 ∨ E19N21STS21.M.edgeV e.1 = uc.1.1)).card =
      18 - 2 * E19N21STS21.M.infSz (cfg.p i) := by
  obtain ⟨hE, _, _, _⟩ := edge_props_all
  have hB := cfg.hB i
  have hsz : E19N21STS21.M.infSz (cfg.p i) = E19N21STS21.M.pop15 (cfg.m i) := (validInfo_fields hB.1).2.2.2.2.2.1
  let used : Finset (Fin 6 × Fin 3) := univ.filter fun uc =>
    ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p i) uc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = uc.1.1 ∨ E19N21STS21.M.edgeV e.1 = uc.1.1)
  have hcomp : ((univ : Finset (Fin 6 × Fin 3)).filter fun uc =>
      ¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p i) uc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = uc.1.1 ∨ E19N21STS21.M.edgeV e.1 = uc.1.1)).card + used.card = 18 := by
    have hU : ((univ : Finset (Fin 6 × Fin 3)).filter fun uc =>
        ¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p i) uc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = uc.1.1 ∨ E19N21STS21.M.edgeV e.1 = uc.1.1)) ∪ used = univ := by
      ext uc; simp only [used, mem_union, mem_filter, mem_univ, true_and]
      by_cases h : ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p i) uc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = uc.1.1 ∨ E19N21STS21.M.edgeV e.1 = uc.1.1) <;> simp [h]
    have hd : Disjoint ((univ : Finset (Fin 6 × Fin 3)).filter fun uc =>
        ¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p i) uc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = uc.1.1 ∨ E19N21STS21.M.edgeV e.1 = uc.1.1)) used :=
      disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    rw [← card_union_of_disjoint hd, hU]; simp
  have hused_eq : used.card = 2 * E19N21STS21.M.pop15 (cfg.m i) := by
    let Eset : Finset ℕ := (Finset.range 15).filter fun e => E19N21STS21.M.bitSet (cfg.m i) e = true
    rw [pop15_eq_card]
    let pairOf (e : ℕ) : Finset (Fin 6 × Fin 3) :=
      univ.filter fun uc => E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p i) uc.2.1) e = true ∧ (E19N21STS21.M.edgeU e = uc.1.1 ∨ E19N21STS21.M.edgeV e = uc.1.1)
    have hbiu : used = Eset.biUnion pairOf := by
      ext ⟨u, c⟩; simp only [used, Eset, pairOf, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
      constructor
      · rintro ⟨e, hbc, huv⟩; exact ⟨e.1, ⟨e.2, (valid_color_subset hB.1 c hbc).2⟩, hbc, huv⟩
      · rintro ⟨e, ⟨he, _⟩, hbc, huv⟩; exact ⟨⟨e, he⟩, hbc, huv⟩
    have hpw : (Eset : Set ℕ).PairwiseDisjoint pairOf := by
      intro e1 he1 e2 he2 hne
      show Disjoint (pairOf e1) (pairOf e2); rw [disjoint_left]
      rintro ⟨u, c⟩ h1 h2
      have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2
      have he1_lt := mem_range.mp (mem_filter.mp he1).1
      have he2_lt := mem_range.mp (mem_filter.mp he2).1
      have hd := hB.2.1 c e1 he1_lt e2 he2_lt hne h1'.1 h2'.1
      unfold E19N21STS21.M.edgesDisj at hd
      simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_decide, decide_eq_false_iff_not] at hd
      omega
    have hcard2 : ∀ e ∈ Eset, (pairOf e).card = 2 := by
      intro e he
      have he_lt := mem_range.mp (mem_filter.mp he).1
      have hbm := (mem_filter.mp he).2
      obtain ⟨c0, hbc0⟩ := valid_color_partition hB.1 hbm
      obtain ⟨huv, hv, _, _⟩ := hE e he_lt
      have heq : pairOf e = {(⟨E19N21STS21.M.edgeU e, by omega⟩, c0), (⟨E19N21STS21.M.edgeV e, hv⟩, c0)} := by
        ext ⟨u, c⟩; simp only [pairOf, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro ⟨hbc, hhit⟩
          have hc_eq : c = c0 := by
            by_contra hne
            have hd := valid_color_disj hB.1 hne e
            dsimp only [FiveBlockCfg.p] at hbc hbc0
            rw [hbc, hbc0] at hd; simp at hd
          subst hc_eq
          rcases hhit with h | h <;> simp [h]
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have hce : c = c0 := Fin.ext h2; subst hce; exact ⟨hbc0, Or.inl h1.symm⟩
          · have hce : c = c0 := Fin.ext h2; subst hce; exact ⟨hbc0, Or.inr h1.symm⟩
      rw [heq, card_pair]
      intro h; simp only [Prod.mk.injEq, Fin.ext_iff] at h; omega
    rw [hbiu, card_biUnion hpw, sum_congr rfl hcard2, sum_const, smul_eq_mul, mul_comm]
  omega

private lemma FiveBlockCfg.row_sum (cfg : FiveBlockCfg) (i : Fin 5) :
    ∑ j ∈ (univ : Finset (Fin 5)).erase i, (cfg.T1Set i j).card = 18 - 2 * E19N21STS21.M.infSz (cfg.p i) := by
  let A : Finset (Fin 6 × Fin 3) := univ.filter fun uc =>
    ¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p i) uc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = uc.1.1 ∨ E19N21STS21.M.edgeV e.1 = uc.1.1)
  rw [← cfg.avail_u_card i]
  let part (j : Fin 5) : Finset (Fin 6 × Fin 3) := A.filter fun uc => ∃ cj : Fin 3, cfg.hasT1 uc.1 i uc.2 j cj
  have hcard_j : ∀ j ∈ (univ : Finset (Fin 5)).erase i, (cfg.T1Set i j).card = (part j).card := by
    intro j _
    let proj : Fin 6 × Fin 3 × Fin 3 → Fin 6 × Fin 3 := fun t => (t.1, t.2.1)
    have hinj : Set.InjOn proj (cfg.T1Set i j : Set _) := by
      intro t1 ht1 t2 ht2 heq
      have h1 := (mem_filter.mp ht1).2; have h2 := (mem_filter.mp ht2).2
      dsimp only [proj] at heq
      have hu : t1.1 = t2.1 := (Prod.mk.inj heq).1
      have hci : t1.2.1 = t2.2.1 := (Prod.mk.inj heq).2
      have hno : ¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p i) t1.2.1.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = t1.1.1 ∨ E19N21STS21.M.edgeV e.1 = t1.1.1) :=
        fun hex => cfg.hpm_none t1.1 i t1.2.1 hex j t1.2.2 h1
      obtain ⟨p0, _, huniq⟩ := cfg.hpm_exist t1.1 i t1.2.1 hno
      have hp1 : (j, t1.2.2) = p0 := huniq (j, t1.2.2) h1
      have hp2 : (j, t2.2.2) = p0 := huniq (j, t2.2.2) (by rw [hu, hci]; exact h2)
      have hcj : t1.2.2 = t2.2.2 := congrArg (Prod.snd : Fin 5 × Fin 3 → Fin 3) (hp1.trans hp2.symm)
      exact Prod.ext hu (Prod.ext hci hcj)
    have himg : (cfg.T1Set i j).image proj = part j := by
      ext ⟨u, ci⟩; simp only [mem_image, FiveBlockCfg.T1Set, part, A, mem_filter, mem_univ, true_and, proj]
      constructor
      · rintro ⟨⟨u', ci', cj'⟩, h, heq⟩
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        exact ⟨fun hex => cfg.hpm_none u' i ci' hex j cj' h, cj', h⟩
      · rintro ⟨_, cj, h⟩; exact ⟨(u, ci, cj), h, rfl⟩
    rw [← himg, card_image_of_injOn hinj]
  rw [sum_congr rfl hcard_j, ← card_biUnion]
  · congr 1; ext ⟨u, ci⟩
    simp only [mem_biUnion, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨j, _, hmem⟩; exact (mem_filter.mp hmem).1
    · intro hmem
      have hno := (mem_filter.mp hmem).2
      obtain ⟨⟨j, cj⟩, hj, _⟩ := cfg.hpm_exist u i ci hno
      exact ⟨j, (cfg.hne_blk u i ci j cj hj).symm, mem_filter.mpr ⟨hmem, cj, hj⟩⟩
  · intro j1 _ j2 _ hne
    show Disjoint (part j1) (part j2); rw [disjoint_left]
    rintro ⟨u, ci⟩ h1 h2
    have hno := (mem_filter.mp (mem_filter.mp h1).1).2
    obtain ⟨cj1, ht1⟩ := (mem_filter.mp h1).2
    obtain ⟨cj2, ht2⟩ := (mem_filter.mp h2).2
    obtain ⟨p0, _, huniq⟩ := cfg.hpm_exist u i ci hno
    have e1 := huniq (j1, cj1) ht1
    have e2 := huniq (j2, cj2) ht2
    exact hne (congrArg Prod.fst (e1.trans e2.symm))

private lemma FiveBlockCfg.avail_total_at_u (cfg : FiveBlockCfg) (u : Fin 6) :
    ((univ : Finset (Fin 5 × Fin 3)).filter fun bc =>
      ¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p bc.1) bc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1)).card = 10 := by
  obtain ⟨hE, hP, _, _⟩ := edge_props_all
  let used : Finset (Fin 5 × Fin 3) := univ.filter fun bc =>
    ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p bc.1) bc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1)
  have hcomp : ((univ : Finset (Fin 5 × Fin 3)).filter fun bc =>
      ¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p bc.1) bc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1)).card + used.card = 15 := by
    have hU : ((univ : Finset (Fin 5 × Fin 3)).filter fun bc =>
        ¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p bc.1) bc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1)) ∪ used = univ := by
      ext bc; simp only [used, mem_union, mem_filter, mem_univ, true_and]
      by_cases h : ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p bc.1) bc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1) <;> simp [h]
    have hd : Disjoint ((univ : Finset (Fin 5 × Fin 3)).filter fun bc =>
        ¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p bc.1) bc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1)) used :=
      disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    rw [← card_union_of_disjoint hd, hU]; simp
  -- Bijection between used and {v : Fin 6 | v ≠ u} (size 5)
  let Vother : Finset (Fin 6) := univ.erase u
  have hV_card : Vother.card = 5 := by rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
  have hused_5 : used.card = 5 := by
    suffices h : used.card = Vother.card by omega
    let f : Fin 5 × Fin 3 → Fin 6 := fun bc =>
      if h : ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p bc.1) bc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1) then
        let e := Classical.choose h
        if E19N21STS21.M.edgeU e.1 = u.1 then ⟨E19N21STS21.M.edgeV e.1, (hE e.1 e.2).2.1⟩
        else ⟨E19N21STS21.M.edgeU e.1, by have := hE e.1 e.2; omega⟩
      else u
    have hf_edge : ∀ bc ∈ used, ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p bc.1) bc.2.1) e.1 = true ∧
        f bc ≠ u ∧ e.1 = E19N21STS21.M.edgeIdx u.1 (f bc).1 := by
      intro bc hbc
      have hex := (mem_filter.mp hbc).2
      set e := Classical.choose hex
      have he := Classical.choose_spec hex
      obtain ⟨huv, hv, hiu, hiv⟩ := hE e.1 e.2
      refine ⟨e, he.1, ?_, ?_⟩
      · simp only [f, dif_pos hex]
        split_ifs with hu
        · intro heq; have hval : E19N21STS21.M.edgeV e.1 = u.1 := congrArg Fin.val heq
          have hu' : E19N21STS21.M.edgeU e.1 = u.1 := hu
          omega
        · intro heq; have hval : E19N21STS21.M.edgeU e.1 = u.1 := congrArg Fin.val heq
          have hu' : E19N21STS21.M.edgeU e.1 ≠ u.1 := hu
          exact hu' hval
      · simp only [f, dif_pos hex]
        split_ifs with hu
        · have hu' : E19N21STS21.M.edgeU e.1 = u.1 := hu
          change e.1 = E19N21STS21.M.edgeIdx u.1 (E19N21STS21.M.edgeV e.1)
          rw [← hu', hiu]
        · have hv_eq : E19N21STS21.M.edgeV e.1 = u.1 := by rcases he.2 with h | h; exact (hu h).elim; exact h
          change e.1 = E19N21STS21.M.edgeIdx u.1 (E19N21STS21.M.edgeU e.1)
          rw [← hv_eq, hiv]
    have hinj : Set.InjOn f (used : Set _) := by
      intro bc1 h1 bc2 h2 heq
      obtain ⟨e1, hbe1, hne1, he1⟩ := hf_edge bc1 h1
      obtain ⟨e2, hbe2, hne2, he2⟩ := hf_edge bc2 h2
      have he12 : e1 = e2 := Fin.ext (by rw [he1, he2, heq])
      subst he12
      have hb1 : bc1.1 = bc2.1 := by
        by_contra hne
        have hd := (masksDisj15_iff ..).mp (cfg.hdisj bc1.1 bc2.1 hne) e1.1 e1.2
        rw [(valid_color_subset (cfg.hB bc1.1).1 bc1.2 hbe1).2, (valid_color_subset (cfg.hB bc2.1).1 bc2.2 hbe2).2] at hd
        simp at hd
      have hc1 : bc1.2 = bc2.2 := by
        rcases bc1 with ⟨b1, c1⟩; rcases bc2 with ⟨b2, c2⟩; dsimp at hb1; subst hb1
        by_contra hne
        have hd := valid_color_disj (cfg.hB b1).1 hne e1.1
        dsimp only [FiveBlockCfg.p] at hbe1 hbe2
        rw [hbe1, hbe2] at hd; simp at hd
      exact Prod.ext hb1 hc1
    have himg : used.image f = Vother := by
      ext v; simp only [mem_image, Vother, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨bc, hbc, rfl⟩; exact (hf_edge bc hbc).choose_spec.2.1
      · intro hvu
        have hvu_val : u.1 ≠ v.1 := fun h => hvu (Fin.ext h.symm)
        obtain ⟨he_lt, huv_cases⟩ := hP u.1 u.2 v.1 v.2 hvu_val
        obtain ⟨i, hbi⟩ := cfg.hpart (E19N21STS21.M.edgeIdx u.1 v.1) he_lt
        obtain ⟨c, hbc⟩ := valid_color_partition (cfg.hB i).1 hbi
        have hmem : (i, c) ∈ used := by
          refine mem_filter.mpr ⟨mem_univ _, ⟨E19N21STS21.M.edgeIdx u.1 v.1, he_lt⟩, hbc, ?_⟩
          rcases huv_cases with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl h1
          · exact Or.inr h2
        refine ⟨(i, c), hmem, ?_⟩
        obtain ⟨e', hbe', hne', he'⟩ := hf_edge (i, c) hmem
        have hne'_val : u.1 ≠ (f (i, c)).1 := fun h => hne' (Fin.ext h.symm)
        -- Since color c of block i is a matching and both e' and edgeIdx u v hit u, they must be equal!
        have heq_e : e'.1 = E19N21STS21.M.edgeIdx u.1 v.1 := by
          by_contra hne_e
          have hd := (cfg.hB i).2.1 c e'.1 e'.2 (E19N21STS21.M.edgeIdx u.1 v.1) he_lt hne_e hbe' hbc
          have h_u1 : E19N21STS21.M.edgeU e'.1 = u.1 ∨ E19N21STS21.M.edgeV e'.1 = u.1 := by
            have := (hP u.1 u.2 (f (i, c)).1 (f (i, c)).2 hne'_val).2
            rw [← he'] at this; rcases this with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
          have h_u2 : E19N21STS21.M.edgeU (E19N21STS21.M.edgeIdx u.1 v.1) = u.1 ∨ E19N21STS21.M.edgeV (E19N21STS21.M.edgeIdx u.1 v.1) = u.1 := by
            rcases huv_cases with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
          unfold E19N21STS21.M.edgesDisj at hd
          simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_decide, decide_eq_false_iff_not] at hd
          omega
        rw [he'] at heq_e
        rcases (edgeIdx_eq_iff u.2 (f (i, c)).2 hne'_val u.2 v.2 hvu_val).mp heq_e with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Fin.ext h2
        · exact (hvu_val h1).elim
    rw [← himg, card_image_of_injOn hinj]
  omega

-- Block permutation and vertex permutation of FiveBlockCfg
private def FiveBlockCfg.permBlocks (cfg : FiveBlockCfg) (π : Equiv.Perm (Fin 5)) : FiveBlockCfg where
  m i := cfg.m (π i)
  hB i := cfg.hB (π i)
  hdisj i j hij := cfg.hdisj (π i) (π j) (π.injective.ne hij)
  hpart e he := let ⟨i, hi⟩ := cfg.hpart e he; ⟨π.symm i, by simpa using hi⟩
  hasT1 u i ci j cj := cfg.hasT1 u (π i) ci (π j) cj
  hsym u i ci j cj := cfg.hsym u (π i) ci (π j) cj
  hne_blk u i ci j cj h := fun heq => cfg.hne_blk u (π i) ci (π j) cj h (congrArg π heq)
  hT1_valid i j hij := cfg.hT1_valid (π i) (π j) (π.injective.ne hij)
  hpm_exist u i ci hno := by
    obtain ⟨⟨j0, cj0⟩, h1, h2⟩ := cfg.hpm_exist u (π i) ci hno
    refine ⟨(π.symm j0, cj0), by simpa using h1, fun ⟨j, cj⟩ hj => ?_⟩
    have := h2 (π j, cj) hj
    exact Prod.ext (π.injective (by simpa using (Prod.mk.inj this).1)) (Prod.mk.inj this).2
  hpm_none u i ci hex j cj := cfg.hpm_none u (π i) ci hex (π j) cj

private noncomputable def FiveBlockCfg.permVerts (cfg : FiveBlockCfg) (vp : ℕ) (hvp : E19N21STS21.M.isPerm6 vp = true) : FiveBlockCfg :=
  let π := E19N21STS21.perm6Of vp hvp
  let m' : Fin 5 → ℕ := fun i => E19N21STS21.M.applyVPMask vp (cfg.p i)
  let σ : Fin 5 → Equiv.Perm (Fin 3) := fun i => Classical.choose (IsColBlock_perm hvp (cfg.hB i)).2
  have hσ : ∀ i c e', E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (m' i))) (σ i c).1) e' = true ↔
      ∃ e < 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p i) c.1) e = true ∧ E19N21STS21.M.edgeIdx (E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeU e)) (E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeV e)) = e' :=
    fun i => Classical.choose_spec (IsColBlock_perm hvp (cfg.hB i)).2
  have hhits : ∀ i u c,
      (∃ e' : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (m' i))) c.1) e'.1 = true ∧ (E19N21STS21.M.edgeU e'.1 = u.1 ∨ E19N21STS21.M.edgeV e'.1 = u.1)) ↔
      (∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p i) ((σ i).symm c).1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = (π.symm u).1 ∨ E19N21STS21.M.edgeV e.1 = (π.symm u).1)) := by
    intro i u c
    have h1 := hσ i ((σ i).symm c)
    simp only [Equiv.apply_symm_apply] at h1
    constructor
    · rintro ⟨e', hbe', huv'⟩
      obtain ⟨e, he, hbe, heq⟩ := (h1 e'.1).mp hbe'
      rw [← heq] at huv'
      have hu_eq : u.1 = E19N21STS21.M.vpApply vp (π.symm u).1 := by
        have h := congrArg Fin.val (π.apply_symm_apply u); dsimp only [π] at h; rw [perm6Of_val] at h; exact h.symm
      rw [hu_eq] at huv'
      exact ⟨⟨e, he⟩, hbe, (perm6_edge_hits_iff hvp he (π.symm u)).mp huv'⟩
    · rintro ⟨e, hbe, huv⟩
      obtain ⟨hE, hP, _, _⟩ := edge_props_all
      obtain ⟨huv_e, hv_e, _, _⟩ := hE e.1 e.2
      have hu_e : E19N21STS21.M.edgeU e.1 < 6 := by omega
      have hne_e : E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeU e.1) ≠ E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeV e.1) := fun h => by
        have := congrArg Fin.val (π.injective (Fin.ext (a := π ⟨E19N21STS21.M.edgeU e.1, hu_e⟩) (b := π ⟨E19N21STS21.M.edgeV e.1, hv_e⟩) h))
        dsimp at this; omega
      have he'_lt : E19N21STS21.M.edgeIdx (E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeU e.1)) (E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeV e.1)) < 15 :=
        (hP (E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeU e.1)) (π ⟨E19N21STS21.M.edgeU e.1, hu_e⟩).2 (E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeV e.1)) (π ⟨E19N21STS21.M.edgeV e.1, hv_e⟩).2 hne_e).1
      refine ⟨⟨_, he'_lt⟩, ?_, ?_⟩
      · exact (h1 _).mpr ⟨e.1, e.2, hbe, rfl⟩
      · have hu_eq : u.1 = E19N21STS21.M.vpApply vp (π.symm u).1 := by
          have h := congrArg Fin.val (π.apply_symm_apply u); dsimp only [π] at h; rw [perm6Of_val] at h; exact h.symm
        rw [hu_eq]; exact (perm6_edge_hits_iff hvp e.2 (π.symm u)).mpr huv
  { m := m'
    hB := fun i => (IsColBlock_perm hvp (cfg.hB i)).1
    hdisj := fun i j hij => by
      rw [masksDisj15_iff]; intro e' _
      by_contra h
      have hb12 : E19N21STS21.M.bitSet (m' i) e' = true ∧ E19N21STS21.M.bitSet (m' j) e' = true := by
        revert h; cases E19N21STS21.M.bitSet (m' i) e' <;> cases E19N21STS21.M.bitSet (m' j) e' <;> simp
      dsimp only [m', FiveBlockCfg.p] at hb12
      rw [applyVPMask_bitSet hvp (cfg.hB i).1 e'] at hb12
      rw [applyVPMask_bitSet hvp (cfg.hB j).1 e'] at hb12
      obtain ⟨⟨e1, he1, hbe1, hm1⟩, ⟨e2, he2, hbe2, hm2⟩⟩ := hb12
      have heq := perm6_edge_inj hvp he1 he2 (hm1.trans hm2.symm)
      subst heq
      have hd := (masksDisj15_iff ..).mp (cfg.hdisj i j hij) e1 he1
      rw [hbe1, hbe2] at hd; simp at hd
    hpart := fun e' he' => by
      obtain ⟨hE, hP, _, _⟩ := edge_props_all
      obtain ⟨huv', hv', _, _⟩ := hE e' he'
      have hu' : E19N21STS21.M.edgeU e' < 6 := by omega
      let a := π.symm ⟨E19N21STS21.M.edgeU e', hu'⟩; let b := π.symm ⟨E19N21STS21.M.edgeV e', hv'⟩
      have hab : a.1 ≠ b.1 := fun h => by
        have := congrArg Fin.val (π.symm.injective (Fin.ext h)); dsimp at this; omega
      obtain ⟨he_lt, huv_ab⟩ := hP a.1 a.2 b.1 b.2 hab
      obtain ⟨i, hbi⟩ := cfg.hpart (E19N21STS21.M.edgeIdx a.1 b.1) he_lt
      refine ⟨i, ?_⟩
      dsimp only [m', FiveBlockCfg.p]
      rw [applyVPMask_bitSet hvp (cfg.hB i).1 e']
      refine ⟨E19N21STS21.M.edgeIdx a.1 b.1, he_lt, hbi, ?_⟩
      have hpa : E19N21STS21.M.vpApply vp a.1 = E19N21STS21.M.edgeU e' := by
        have h := congrArg Fin.val (π.apply_symm_apply ⟨E19N21STS21.M.edgeU e', hu'⟩); dsimp only [π, a] at h ⊢; rwa [perm6Of_val] at h
      have hpb : E19N21STS21.M.vpApply vp b.1 = E19N21STS21.M.edgeV e' := by
        have h := congrArg Fin.val (π.apply_symm_apply ⟨E19N21STS21.M.edgeV e', hv'⟩); dsimp only [π, b] at h ⊢; rwa [perm6Of_val] at h
      rcases huv_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hpa, hpb, (hE e' he').2.2.1]
      · rw [h1, h2, hpa, hpb, (hE e' he').2.2.2]
    hasT1 := fun u i ci j cj => cfg.hasT1 (π.symm u) i ((σ i).symm ci) j ((σ j).symm cj)
    hsym := fun u i ci j cj => cfg.hsym (π.symm u) i ((σ i).symm ci) j ((σ j).symm cj)
    hne_blk := fun u i ci j cj h => cfg.hne_blk (π.symm u) i ((σ i).symm ci) j ((σ j).symm cj) h
    hT1_valid := fun i j hij => by
      -- Directly verify T1Valid by mapping through (π, σ i, σ j)
      have horig := cfg.hT1_valid i j hij
      have hallow : ∀ u ci cj, T1Allowed (cfg.m i) (cfg.m j) u ci cj → T1Allowed (m' i) (m' j) (π u) (σ i ci) (σ j cj) := by
        intro u ci cj ⟨ha1, ha2, ha3⟩
        refine ⟨?_, ?_, ?_⟩
        · intro hex; have := (hhits i (π u) (σ i ci)).mp hex; simp only [Equiv.symm_apply_apply] at this; exact ha1 this
        · intro hex; have := (hhits j (π u) (σ j cj)).mp hex; simp only [Equiv.symm_apply_apply] at this; exact ha2 this
        · rintro ⟨c1', hc1', e1', hbe1', hu1', hv1', c2', hc2', e2', hbe2', hu2', hv2', hd'⟩
          have h1 := hσ i ((σ i).symm c1') e1'.1; simp only [Equiv.apply_symm_apply] at h1
          obtain ⟨e1, he1, hbe1, heq1⟩ := h1.mp hbe1'
          have h2 := hσ j ((σ j).symm c2') e2'.1; simp only [Equiv.apply_symm_apply] at h2
          obtain ⟨e2, he2, hbe2, heq2⟩ := h2.mp hbe2'
          rw [← heq1] at hu1' hv1' hd'; rw [← heq2] at hu2' hv2' hd'
          have hnot1 : ¬ (E19N21STS21.M.edgeU e1 = u.1 ∨ E19N21STS21.M.edgeV e1 = u.1) := fun h => by
            rcases (perm6_edge_hits_iff hvp he1 u).mpr h with h' | h' <;> contradiction
          have hnot2 : ¬ (E19N21STS21.M.edgeU e2 = u.1 ∨ E19N21STS21.M.edgeV e2 = u.1) := fun h => by
            rcases (perm6_edge_hits_iff hvp he2 u).mpr h with h' | h' <;> contradiction
          rw [perm6_edge_disj hvp he1 he2] at hd'
          exact ha3 ⟨(σ i).symm c1', fun h => hc1' (by rw [← h, Equiv.apply_symm_apply]),
            ⟨e1, he1⟩, hbe1, fun h => hnot1 (Or.inl h), fun h => hnot1 (Or.inr h),
            (σ j).symm c2', fun h => hc2' (by rw [← h, Equiv.apply_symm_apply]),
            ⟨e2, he2⟩, hbe2, fun h => hnot2 (Or.inl h), fun h => hnot2 (Or.inr h), hd'⟩
      have third_perm : ∀ (τ : Equiv.Perm (Fin 3)) (a b : Fin 3), a ≠ b → thirdCol (τ a) (τ b) = τ (thirdCol a b) := by
        intro τ a b hab
        obtain ⟨_, h1, h2, hall⟩ := thirdCol_spec (τ.injective.ne hab)
        obtain ⟨_, h1', h2', _⟩ := thirdCol_spec hab
        rcases hall (τ (thirdCol a b)) with h | h | h
        · exact (h1' (τ.injective h)).elim
        · exact (h2' (τ.injective h)).elim
        · exact h.symm
      constructor
      · intro t ht
        have hm := (mem_filter.mp ht).2
        have h := hallow (π.symm t.1) ((σ i).symm t.2.1) ((σ j).symm t.2.2)
          (horig.1 (π.symm t.1, (σ i).symm t.2.1, (σ j).symm t.2.2) (mem_filter.mpr ⟨mem_univ _, hm⟩))
        simpa using h
      · intro t1 ht1 t2 ht2 hne
        let a : Fin 6 × Fin 3 × Fin 3 := (π.symm t1.1, (σ i).symm t1.2.1, (σ j).symm t1.2.2)
        let b : Fin 6 × Fin 3 × Fin 3 := (π.symm t2.1, (σ i).symm t2.2.1, (σ j).symm t2.2.2)
        have ha : a ∈ univ.filter fun t : Fin 6 × Fin 3 × Fin 3 => cfg.hasT1 t.1 i t.2.1 j t.2.2 :=
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht1).2⟩
        have hb : b ∈ univ.filter fun t : Fin 6 × Fin 3 × Fin 3 => cfg.hasT1 t.1 i t.2.1 j t.2.2 :=
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht2).2⟩
        have hab : a ≠ b := fun h => hne (Prod.ext (π.symm.injective (congrArg Prod.fst h))
          (Prod.ext ((σ i).symm.injective (congrArg (fun x => x.2.1) h)) ((σ j).symm.injective (congrArg (fun x => x.2.2) h))))
        have hnc := horig.2 a ha b hb hab
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨hu, hcc⟩
          exact hnc.1 ⟨congrArg π.symm hu, hcc.imp (congrArg (σ i).symm) (congrArg (σ j).symm)⟩
        · rintro ⟨hc1, hc2⟩
          exact hnc.2.1 ⟨congrArg (σ i).symm hc1, congrArg (σ j).symm hc2⟩
        · intro hu hc1 hc2
          have hua : a.1 ≠ b.1 := π.symm.injective.ne hu
          have hca : a.2.1 ≠ b.2.1 := (σ i).symm.injective.ne hc1
          have hcb : a.2.2 ≠ b.2.2 := (σ j).symm.injective.ne hc2
          obtain ⟨h3a, h3b⟩ := hnc.2.2 hua hca hcb
          have hpa1 : E19N21STS21.M.vpApply vp a.1.1 = t1.1.1 := by
            have h := congrArg Fin.val (π.apply_symm_apply t1.1); dsimp only [π, a] at h ⊢; rwa [perm6Of_val] at h
          have hpb1 : E19N21STS21.M.vpApply vp b.1.1 = t2.1.1 := by
            have h := congrArg Fin.val (π.apply_symm_apply t2.1); dsimp only [π, b] at h ⊢; rwa [perm6Of_val] at h
          constructor
          · intro e' hbe'
            have hth : thirdCol t1.2.1 t2.2.1 = σ i (thirdCol a.2.1 b.2.1) := by
              rw [← third_perm (σ i) a.2.1 b.2.1 hca]; simp [a, b]
            rw [hth] at hbe'
            obtain ⟨e, he, hbe, heq⟩ := (hσ i (thirdCol a.2.1 b.2.1) e'.1).mp hbe'
            rw [← heq]
            rcases h3a ⟨e, he⟩ hbe with h1 | h1 | h2 | h2
            · rcases (perm6_edge_hits_iff hvp he a.1).mpr (Or.inl h1) with h' | h' <;> simp [hpa1] at h' <;> simp [h']
            · rcases (perm6_edge_hits_iff hvp he a.1).mpr (Or.inr h1) with h' | h' <;> simp [hpa1] at h' <;> simp [h']
            · rcases (perm6_edge_hits_iff hvp he b.1).mpr (Or.inl h2) with h' | h' <;> simp [hpb1] at h' <;> simp [h']
            · rcases (perm6_edge_hits_iff hvp he b.1).mpr (Or.inr h2) with h' | h' <;> simp [hpb1] at h' <;> simp [h']
          · intro e' hbe'
            have hth : thirdCol t1.2.2 t2.2.2 = σ j (thirdCol a.2.2 b.2.2) := by
              rw [← third_perm (σ j) a.2.2 b.2.2 hcb]; simp [a, b]
            rw [hth] at hbe'
            obtain ⟨e, he, hbe, heq⟩ := (hσ j (thirdCol a.2.2 b.2.2) e'.1).mp hbe'
            rw [← heq]
            rcases h3b ⟨e, he⟩ hbe with h1 | h1 | h2 | h2
            · rcases (perm6_edge_hits_iff hvp he a.1).mpr (Or.inl h1) with h' | h' <;> simp [hpa1] at h' <;> simp [h']
            · rcases (perm6_edge_hits_iff hvp he a.1).mpr (Or.inr h1) with h' | h' <;> simp [hpa1] at h' <;> simp [h']
            · rcases (perm6_edge_hits_iff hvp he b.1).mpr (Or.inl h2) with h' | h' <;> simp [hpb1] at h' <;> simp [h']
            · rcases (perm6_edge_hits_iff hvp he b.1).mpr (Or.inr h2) with h' | h' <;> simp [hpb1] at h' <;> simp [h']
    hpm_exist := fun u i ci hno => by
      have hno' := fun h => hno ((hhits i u ci).mpr h)
      obtain ⟨⟨j0, cj0⟩, h1, h2⟩ := cfg.hpm_exist (π.symm u) i ((σ i).symm ci) hno'
      refine ⟨(j0, σ j0 cj0), by simpa using h1, fun ⟨j, cj⟩ hj => ?_⟩
      have heq := h2 (j, (σ j).symm cj) hj
      have hj_eq : j = j0 := congrArg Prod.fst heq
      subst hj_eq
      have hcj_eq : (σ j).symm cj = cj0 := congrArg Prod.snd heq
      exact Prod.ext rfl (by rw [← hcj_eq, Equiv.apply_symm_apply])
    hpm_none := fun u i ci hex j cj => cfg.hpm_none (π.symm u) i ((σ i).symm ci) ((hhits i u ci).mp hex) j ((σ j).symm cj) }

private lemma ite_true_eq_true_iff (c b : Bool) : (if c = true then true else b) = true ↔ c = true ∨ b = true := by
  cases c <;> simp

-- Refutation 1: Farkas 0/1 cuts (all 30 cuts by omega!)
private lemma ite_blt_imp {a b : ℕ} {c : Bool} (h : (if Nat.blt a b = true then true else c) = true)
    (hle : b ≤ a) : c = true := by
  have hf : Nat.blt a b = false := by rw [nat_blt_eq_decide]; exact decide_eq_false (by omega)
  rwa [hf] at h

private lemma ite_f31_imp {rA rB rC rQ cAB cAC cBC cAM cBM cCM : ℕ} {c : Bool}
    (h : (if E19N21STS21.M.farkas31 rA rB rC rQ cAB cAC cBC cAM cBM cCM = true then true else c) = true)
    (hle : rA + rB + rC ≤ rQ + (2 * (cAB + cAC + cBC) + (cAM + cBM + cCM))) : c = true := by
  have hf : E19N21STS21.M.farkas31 rA rB rC rQ cAB cAC cBC cAM cBM cCM = false := by
    unfold E19N21STS21.M.farkas31; simp only [nat_blt_eq_decide, nat_add_eq, nat_mul_eq]
    exact decide_eq_false (by omega)
  rwa [hf] at h

private lemma farkas01_sound
    {x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 r0 r1 r2 r3 r4 : ℕ}
    (hr0 : x01 + x02 + x03 + x04 = r0) (hr1 : x01 + x12 + x13 + x14 = r1)
    (hr2 : x02 + x12 + x23 + x24 = r2) (hr3 : x03 + x13 + x23 + x34 = r3)
    (hr4 : x04 + x14 + x24 + x34 = r4)
    (h01 : x01 ≤ c01) (h02 : x02 ≤ c02) (h03 : x03 ≤ c03) (h04 : x04 ≤ c04)
    (h12 : x12 ≤ c12) (h13 : x13 ≤ c13) (h14 : x14 ≤ c14)
    (h23 : x23 ≤ c23) (h24 : x24 ≤ c24) (h34 : x34 ≤ c34)
    (hf : E19N21STS21.M.farkas01Refutes r0 r1 r2 r3 r4 c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 = true) : False := by
  unfold E19N21STS21.M.farkas01Refutes at hf
  replace hf := ite_blt_imp hf (by omega)
  replace hf := ite_blt_imp hf (by omega)
  replace hf := ite_blt_imp hf (by omega)
  replace hf := ite_blt_imp hf (by omega)
  replace hf := ite_blt_imp hf (by omega)
  replace hf := ite_blt_imp hf (by omega)
  replace hf := ite_blt_imp hf (by omega)
  replace hf := ite_blt_imp hf (by omega)
  replace hf := ite_blt_imp hf (by omega)
  replace hf := ite_blt_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  replace hf := ite_f31_imp hf (by omega)
  exact Bool.noConfusion hf

-- Refutation 2: indep6Refutes (O(1) block-level independent set >= 6 at some u)
private lemma indep6_sound (cfg : FiveBlockCfg)
    {cd01 cd02 cd03 cd04 cd12 cd13 cd14 cd23 cd24 cd34 : ℕ}
    (hd01 : ∀ u : Fin 6, E19N21STS21.M.isDisjAtU (E19N21STS21.M.infInvVP (cfg.p 0)) cd01 u.1 = true → ∀ ci cj, ¬ T1Allowed (cfg.m 0) (cfg.m 1) u ci cj)
    (hd02 : ∀ u : Fin 6, E19N21STS21.M.isDisjAtU (E19N21STS21.M.infInvVP (cfg.p 0)) cd02 u.1 = true → ∀ ci cj, ¬ T1Allowed (cfg.m 0) (cfg.m 2) u ci cj)
    (hd03 : ∀ u : Fin 6, E19N21STS21.M.isDisjAtU (E19N21STS21.M.infInvVP (cfg.p 0)) cd03 u.1 = true → ∀ ci cj, ¬ T1Allowed (cfg.m 0) (cfg.m 3) u ci cj)
    (hd04 : ∀ u : Fin 6, E19N21STS21.M.isDisjAtU (E19N21STS21.M.infInvVP (cfg.p 0)) cd04 u.1 = true → ∀ ci cj, ¬ T1Allowed (cfg.m 0) (cfg.m 4) u ci cj)
    (hd12 : ∀ u : Fin 6, E19N21STS21.M.isDisjAtU (E19N21STS21.M.infInvVP (cfg.p 1)) cd12 u.1 = true → ∀ ci cj, ¬ T1Allowed (cfg.m 1) (cfg.m 2) u ci cj)
    (hd13 : ∀ u : Fin 6, E19N21STS21.M.isDisjAtU (E19N21STS21.M.infInvVP (cfg.p 1)) cd13 u.1 = true → ∀ ci cj, ¬ T1Allowed (cfg.m 1) (cfg.m 3) u ci cj)
    (hd14 : ∀ u : Fin 6, E19N21STS21.M.isDisjAtU (E19N21STS21.M.infInvVP (cfg.p 1)) cd14 u.1 = true → ∀ ci cj, ¬ T1Allowed (cfg.m 1) (cfg.m 4) u ci cj)
    (hd23 : ∀ u : Fin 6, E19N21STS21.M.isDisjAtU (E19N21STS21.M.infInvVP (cfg.p 2)) cd23 u.1 = true → ∀ ci cj, ¬ T1Allowed (cfg.m 2) (cfg.m 3) u ci cj)
    (hd24 : ∀ u : Fin 6, E19N21STS21.M.isDisjAtU (E19N21STS21.M.infInvVP (cfg.p 2)) cd24 u.1 = true → ∀ ci cj, ¬ T1Allowed (cfg.m 2) (cfg.m 4) u ci cj)
    (hd34 : ∀ u : Fin 6, E19N21STS21.M.isDisjAtU (E19N21STS21.M.infInvVP (cfg.p 3)) cd34 u.1 = true → ∀ ci cj, ¬ T1Allowed (cfg.m 3) (cfg.m 4) u ci cj)
    (hind : E19N21STS21.M.indep6Refutes (cfg.p 0) (cfg.p 1) (cfg.p 2) (cfg.p 3) (cfg.p 4)
      cd01 cd02 cd03 cd04 cd12 cd13 cd14 cd23 cd24 cd34 = true) : False := by
  have hblk_indep : ∀ (u : Fin 6) (B : Finset (Fin 5)),
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ ci cj, ¬ cfg.hasT1 u i ci j cj) →
      (∑ i ∈ B, E19N21STS21.M.avAt (E19N21STS21.M.infAv (cfg.p i)) u.1) < 6 := by
    intro u B hno_edge
    let Av : Finset (Fin 5 × Fin 3) := univ.filter fun bc =>
      ¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p bc.1) bc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1)
    let I : Finset (Fin 5 × Fin 3) := Av.filter fun bc => bc.1 ∈ B
    have hAv10 : Av.card = 10 := cfg.avail_total_at_u u
    have hI_card : I.card = ∑ i ∈ B, E19N21STS21.M.avAt (E19N21STS21.M.infAv (cfg.p i)) u.1 := by
      have hbi : I = B.biUnion fun i => ((univ : Finset (Fin 3)).filter fun c =>
          ¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p i) c.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1)).image (fun c => (i, c)) := by
        ext ⟨i, c⟩; simp only [I, Av, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hno, hiB⟩; exact ⟨i, hiB, c, hno, rfl, rfl⟩
        · rintro ⟨i', hi'B, c', hno, rfl, rfl⟩; exact ⟨hno, hi'B⟩
      rw [hbi, card_biUnion]
      · refine sum_congr rfl fun i _ => ?_
        dsimp only [FiveBlockCfg.p]
        rw [card_image_of_injective _ (fun c1 c2 h => congrArg Prod.snd h), avAt_eq_card (cfg.hB i).1 u]
        congr 1
      · intro i1 _ i2 _ hne; show Disjoint _ _; rw [disjoint_left]; rintro ⟨_, _⟩ h1 h2
        obtain ⟨_, _, e1⟩ := mem_image.mp h1; obtain ⟨_, _, e2⟩ := mem_image.mp h2
        exact hne ((congrArg Prod.fst e1).trans (congrArg Prod.fst e2).symm)
    -- Perfect matching maps I injectively into Av \ I
    let partner : Fin 5 × Fin 3 → Fin 5 × Fin 3 := fun bc =>
      if h : bc ∈ Av then Classical.choose (cfg.hpm_exist u bc.1 bc.2 (mem_filter.mp h).2) else bc
    have hp_spec : ∀ bc ∈ I, partner bc ∈ Av \ I ∧ cfg.hasT1 u bc.1 bc.2 (partner bc).1 (partner bc).2 := by
      intro bc hbc
      have hAv : bc ∈ Av := (mem_filter.mp hbc).1
      have hB_bc : bc.1 ∈ B := (mem_filter.mp hbc).2
      have hspec := Classical.choose_spec (cfg.hpm_exist u bc.1 bc.2 (mem_filter.mp hAv).2)
      have ht : cfg.hasT1 u bc.1 bc.2 (partner bc).1 (partner bc).2 := by simpa [partner, dif_pos hAv] using hspec.1
      refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun hex => cfg.hpm_none u (partner bc).1 (partner bc).2 hex bc.1 bc.2 ((cfg.hsym ..).mp ht)⟩,
        fun hinI => ?_⟩, ht⟩
      have hB_p : (partner bc).1 ∈ B := (mem_filter.mp hinI).2
      exact hno_edge bc.1 hB_bc (partner bc).1 hB_p (cfg.hne_blk u bc.1 bc.2 _ _ ht) bc.2 (partner bc).2 ht
    have hinj : Set.InjOn partner (I : Set _) := by
      intro a ha b hb heq
      have hpa := (hp_spec a ha).2; have hpb := (hp_spec b hb).2
      rw [heq] at hpa
      have hAv_p : partner b ∈ Av := (mem_sdiff.mp (hp_spec b hb).1).1
      obtain ⟨q0, _, huniq⟩ := cfg.hpm_exist u (partner b).1 (partner b).2 (mem_filter.mp hAv_p).2
      exact (huniq a ((cfg.hsym ..).mp hpa)).trans (huniq b ((cfg.hsym ..).mp hpb)).symm
    have hle : I.card ≤ (Av \ I).card := by
      calc I.card = (I.image partner).card := (card_image_of_injOn hinj).symm
        _ ≤ (Av \ I).card := card_le_card fun y hy => by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact (hp_spec x hx).1
    have hsubI : I ⊆ Av := filter_subset _ _
    rw [card_sdiff_of_subset hsubI, hAv10, hI_card] at hle
    omega
  have hno_of_disj : ∀ (u : Fin 6) (i j : Fin 5), i ≠ j →
      (∀ ci cj, ¬ T1Allowed (cfg.m i) (cfg.m j) u ci cj) → ∀ ci cj, ¬ cfg.hasT1 u i ci j cj := by
    intro u i j hij hno ci cj ht
    exact hno ci cj ((cfg.hT1_valid i j hij).1 (u, ci, cj) (mem_filter.mpr ⟨mem_univ _, ht⟩))
  have hno_symm : ∀ (u : Fin 6) (i j : Fin 5), (∀ ci cj, ¬ cfg.hasT1 u i ci j cj) → ∀ ci cj, ¬ cfg.hasT1 u j ci i cj :=
    fun u i j h ci cj ht => h cj ci ((cfg.hsym ..).mpr ht)
  have hAtU : ∀ u : Fin 6, E19N21STS21.M.indep6AtU (E19N21STS21.M.infAv (cfg.p 0)) (E19N21STS21.M.infAv (cfg.p 1)) (E19N21STS21.M.infAv (cfg.p 2)) (E19N21STS21.M.infAv (cfg.p 3)) (E19N21STS21.M.infAv (cfg.p 4))
      (E19N21STS21.M.infInvVP (cfg.p 0)) (E19N21STS21.M.infInvVP (cfg.p 1)) (E19N21STS21.M.infInvVP (cfg.p 2)) (E19N21STS21.M.infInvVP (cfg.p 3))
      cd01 cd02 cd03 cd04 cd12 cd13 cd14 cd23 cd24 cd34 u.1 = true → False := by
    intro u hu
    have h2 : ∀ i j : Fin 5, i ≠ j → (∀ ci cj, ¬ cfg.hasT1 u i ci j cj) →
        E19N21STS21.M.avAt (E19N21STS21.M.infAv (cfg.p i)) u.1 + E19N21STS21.M.avAt (E19N21STS21.M.infAv (cfg.p j)) u.1 < 6 := by
      intro i j hij hno
      have := hblk_indep u {i, j} (by
        intro a ha b hb hab
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hno
        · exact hno_symm u _ _ hno
        · exact (hab rfl).elim)
      rwa [sum_pair hij] at this
    have h3 : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
        (∀ ci cj, ¬ cfg.hasT1 u i ci j cj) → (∀ ci cj, ¬ cfg.hasT1 u i ci k cj) → (∀ ci cj, ¬ cfg.hasT1 u j ci k cj) →
        E19N21STS21.M.avAt (E19N21STS21.M.infAv (cfg.p i)) u.1 + E19N21STS21.M.avAt (E19N21STS21.M.infAv (cfg.p j)) u.1 + E19N21STS21.M.avAt (E19N21STS21.M.infAv (cfg.p k)) u.1 < 6 := by
      intro i j k hij hik hjk h1 h2' h3'
      have := hblk_indep u {i, j, k} (by
        intro a ha b hb hab
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact h1
        · exact h2'
        · exact hno_symm u _ _ h1
        · exact (hab rfl).elim
        · exact h3'
        · exact hno_symm u _ _ h2'
        · exact hno_symm u _ _ h3'
        · exact (hab rfl).elim)
      rw [sum_insert (by simp [hij, hik]), sum_pair hjk] at this; omega
    have h4 : ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        (∀ ci cj, ¬ cfg.hasT1 u i ci j cj) → (∀ ci cj, ¬ cfg.hasT1 u i ci k cj) → (∀ ci cj, ¬ cfg.hasT1 u i ci l cj) →
        (∀ ci cj, ¬ cfg.hasT1 u j ci k cj) → (∀ ci cj, ¬ cfg.hasT1 u j ci l cj) → (∀ ci cj, ¬ cfg.hasT1 u k ci l cj) →
        E19N21STS21.M.avAt (E19N21STS21.M.infAv (cfg.p i)) u.1 + E19N21STS21.M.avAt (E19N21STS21.M.infAv (cfg.p j)) u.1 + E19N21STS21.M.avAt (E19N21STS21.M.infAv (cfg.p k)) u.1 + E19N21STS21.M.avAt (E19N21STS21.M.infAv (cfg.p l)) u.1 < 6 := by
      intro i j k l hij hik hil hjk hjl hkl h1 h2' h3' h4' h5' h6'
      have := hblk_indep u {i, j, k, l} (by
        intro a ha b hb hab
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact h1
        · exact h2'
        · exact h3'
        · exact hno_symm u _ _ h1
        · exact (hab rfl).elim
        · exact h4'
        · exact h5'
        · exact hno_symm u _ _ h2'
        · exact hno_symm u _ _ h4'
        · exact (hab rfl).elim
        · exact h6'
        · exact hno_symm u _ _ h3'
        · exact hno_symm u _ _ h5'
        · exact hno_symm u _ _ h6'
        · exact (hab rfl).elim)
      rw [sum_insert (by simp [hij, hik, hil]), sum_insert (by simp [hjk, hjl]), sum_pair hkl] at this; omega
    unfold E19N21STS21.M.indep6AtU at hu
    simp only [Bool.or_eq_true, Bool.and_eq_true, nat_ble_eq_decide, decide_eq_true_eq] at hu
    have n01 := fun h => hno_of_disj u 0 1 (by decide) (hd01 u h)
    have n02 := fun h => hno_of_disj u 0 2 (by decide) (hd02 u h)
    have n03 := fun h => hno_of_disj u 0 3 (by decide) (hd03 u h)
    have n04 := fun h => hno_of_disj u 0 4 (by decide) (hd04 u h)
    have n12 := fun h => hno_of_disj u 1 2 (by decide) (hd12 u h)
    have n13 := fun h => hno_of_disj u 1 3 (by decide) (hd13 u h)
    have n14 := fun h => hno_of_disj u 1 4 (by decide) (hd14 u h)
    have n23 := fun h => hno_of_disj u 2 3 (by decide) (hd23 u h)
    have n24 := fun h => hno_of_disj u 2 4 (by decide) (hd24 u h)
    have n34 := fun h => hno_of_disj u 3 4 (by decide) (hd34 u h)
    rcases hu with ((((((((((((((((((((((((⟨d, g⟩ | ⟨d, g⟩) | ⟨d, g⟩) | ⟨d, g⟩) | ⟨d, g⟩) | ⟨d, g⟩) | ⟨d, g⟩) | ⟨d, g⟩) | ⟨d, g⟩) | ⟨d, g⟩) |
      ⟨⟨⟨d1, d2⟩, d3⟩, g⟩) | ⟨⟨⟨d1, d2⟩, d3⟩, g⟩) | ⟨⟨⟨d1, d2⟩, d3⟩, g⟩) | ⟨⟨⟨d1, d2⟩, d3⟩, g⟩) | ⟨⟨⟨d1, d2⟩, d3⟩, g⟩) |
      ⟨⟨⟨d1, d2⟩, d3⟩, g⟩) | ⟨⟨⟨d1, d2⟩, d3⟩, g⟩) | ⟨⟨⟨d1, d2⟩, d3⟩, g⟩) | ⟨⟨⟨d1, d2⟩, d3⟩, g⟩) | ⟨⟨⟨d1, d2⟩, d3⟩, g⟩) |
      ⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, g⟩) | ⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, g⟩) |
      ⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, g⟩) | ⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, g⟩) | ⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, g⟩)
    · exact absurd g (by have := h2 0 1 (by decide) (n01 d); omega)
    · exact absurd g (by have := h2 0 2 (by decide) (n02 d); omega)
    · exact absurd g (by have := h2 0 3 (by decide) (n03 d); omega)
    · exact absurd g (by have := h2 0 4 (by decide) (n04 d); omega)
    · exact absurd g (by have := h2 1 2 (by decide) (n12 d); omega)
    · exact absurd g (by have := h2 1 3 (by decide) (n13 d); omega)
    · exact absurd g (by have := h2 1 4 (by decide) (n14 d); omega)
    · exact absurd g (by have := h2 2 3 (by decide) (n23 d); omega)
    · exact absurd g (by have := h2 2 4 (by decide) (n24 d); omega)
    · exact absurd g (by have := h2 3 4 (by decide) (n34 d); omega)
    · exact absurd g (by have := h3 0 1 2 (by decide) (by decide) (by decide) (n01 d1) (n02 d2) (n12 d3); omega)
    · exact absurd g (by have := h3 0 1 3 (by decide) (by decide) (by decide) (n01 d1) (n03 d2) (n13 d3); omega)
    · exact absurd g (by have := h3 0 1 4 (by decide) (by decide) (by decide) (n01 d1) (n04 d2) (n14 d3); omega)
    · exact absurd g (by have := h3 0 2 3 (by decide) (by decide) (by decide) (n02 d1) (n03 d2) (n23 d3); omega)
    · exact absurd g (by have := h3 0 2 4 (by decide) (by decide) (by decide) (n02 d1) (n04 d2) (n24 d3); omega)
    · exact absurd g (by have := h3 0 3 4 (by decide) (by decide) (by decide) (n03 d1) (n04 d2) (n34 d3); omega)
    · exact absurd g (by have := h3 1 2 3 (by decide) (by decide) (by decide) (n12 d1) (n13 d2) (n23 d3); omega)
    · exact absurd g (by have := h3 1 2 4 (by decide) (by decide) (by decide) (n12 d1) (n14 d2) (n24 d3); omega)
    · exact absurd g (by have := h3 1 3 4 (by decide) (by decide) (by decide) (n13 d1) (n14 d2) (n34 d3); omega)
    · exact absurd g (by have := h3 2 3 4 (by decide) (by decide) (by decide) (n23 d1) (n24 d2) (n34 d3); omega)
    · exact absurd g (by have := h4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (n01 d1) (n02 d2) (n03 d3) (n12 d4) (n13 d5) (n23 d6); omega)
    · exact absurd g (by have := h4 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (n01 d1) (n02 d2) (n04 d3) (n12 d4) (n14 d5) (n24 d6); omega)
    · exact absurd g (by have := h4 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (n01 d1) (n03 d2) (n04 d3) (n13 d4) (n14 d5) (n34 d6); omega)
    · exact absurd g (by have := h4 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (n02 d1) (n03 d2) (n04 d3) (n23 d4) (n24 d5) (n34 d6); omega)
    · exact absurd g (by have := h4 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (n12 d1) (n13 d2) (n14 d3) (n23 d4) (n24 d5) (n34 d6); omega)
  unfold E19N21STS21.M.indep6Refutes at hind
  simp only [Bool.or_eq_true] at hind
  rcases hind with (((((h0 | h1) | h2) | h3) | h4) | h5)
  · exact hAtU 0 h0
  · exact hAtU 1 h1
  · exact hAtU 2 h2
  · exact hAtU 3 h3
  · exact hAtU 4 h4
  · exact hAtU 5 h5

-- Refutation 3: Hall independent set witness (33 leaves)
private lemma hallIndep_sound (cfg : FiveBlockCfg)
    (hhall : E19N21STS21.M.checkHallIndep (cfg.p 0) (cfg.p 1) (cfg.p 2) (cfg.p 3) (cfg.p 4)
      (cfg.m 0) (cfg.m 1) (cfg.m 2) (cfg.m 3) = true) : False := by
  unfold E19N21STS21.M.checkHallIndep at hhall
  dsimp only at hhall
  set key := cfg.m 0 + 32768 * (cfg.m 1 + 32768 * (cfg.m 2 + 32768 * cfg.m 3))
  set w := E19N21STS21.M.findHallWit key E19N21STS21.M.hallWits
  set uN := Nat.mod w 8
  set imask := Nat.div w 8
  by_cases hbad : (!(Nat.blt uN 6) || Nat.beq imask 0) = true
  · rw [hbad] at hhall; simp at hhall
  · have hbadf := bool_eq_false_of_not_eq_true hbad
    rw [hbadf] at hhall
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, nat_blt_eq_decide, decide_eq_true_eq] at hhall
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', nat_blt_eq_decide, decide_eq_true_eq] at hbadf
    let u : Fin 6 := ⟨uN, hbadf.1⟩
    let infos : ℕ → ℕ := fun k => match k with | 0 => cfg.p 0 | 1 => cfg.p 1 | 2 => cfg.p 2 | 3 => cfg.p 3 | _ => cfg.p 4
    have hinfos : ∀ b : Fin 5, infos b.1 = cfg.p b := fun b => by fin_cases b <;> rfl
    let vs := E19N21STS21.M.collectAvailU infos u.1 15 []
    -- Prove collectAvailU enumerates Av without duplicates and has length 10!
    have hcol_spec : ∀ k acc,
        (∀ x ∈ acc, k ≤ 3 * x.1 + x.2) → acc.Nodup →
        (E19N21STS21.M.collectAvailU infos u.1 k acc).Nodup ∧
        ∀ b c, (b, c) ∈ E19N21STS21.M.collectAvailU infos u.1 k acc ↔
          (b, c) ∈ acc ∨ (3 * b + c < k ∧ c < 3 ∧
            E19N21STS21.M.usesVertPacked (E19N21STS21.M.colorMask (infos b) c) u.1 (E19N21STS21.M.infSz (infos b)) (E19N21STS21.M.infEs (infos b)) = false) := by
      intro k
      induction k with
      | zero => intro acc _ hnd; refine ⟨hnd, fun b c => by simp [E19N21STS21.M.collectAvailU]⟩
      | succ k ih =>
        intro acc hacc hnd; unfold E19N21STS21.M.collectAvailU; simp only [nat_div_eq, nat_mod_eq]
        set b0 := k / 3; set c0 := k % 3
        have hk_eq : 3 * b0 + c0 = k := by omega
        have hc0_lt : c0 < 3 := Nat.mod_lt _ (by omega)
        by_cases huse : E19N21STS21.M.usesVertPacked (E19N21STS21.M.colorMask (infos b0) c0) u.1 (E19N21STS21.M.infSz (infos b0)) (E19N21STS21.M.infEs (infos b0)) = true
        · simp only [huse, ite_true]
          obtain ⟨hnd', hmem⟩ := ih acc (fun x hx => by have := hacc x hx; omega) hnd
          refine ⟨hnd', fun b c => ?_⟩; rw [hmem b c]
          constructor
          · rintro (ha | ⟨hlt, hc, hbf⟩); exact Or.inl ha; exact Or.inr ⟨by omega, hc, hbf⟩
          · rintro (ha | ⟨hlt, hc, hbf⟩)
            · exact Or.inl ha
            · by_cases heq : 3 * b + c = k
              · have hb_eq : b = b0 := by omega
                have hc_eq : c = c0 := by omega
                subst hb_eq; subst hc_eq; rw [huse] at hbf; contradiction
              · exact Or.inr ⟨by omega, hc, hbf⟩
        · have husef := bool_eq_false_of_not_eq_true huse
          simp only [husef, Bool.false_eq_true, ite_false]
          have hnotmem : (b0, c0) ∉ acc := fun hm => by have := hacc (b0, c0) hm; omega
          have hnd1 : ((b0, c0) :: acc).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnd⟩
          have hacc1 : ∀ x ∈ (b0, c0) :: acc, k ≤ 3 * x.1 + x.2 := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'; omega; have := hacc x hx'; omega
          obtain ⟨hnd', hmem⟩ := ih ((b0, c0) :: acc) hacc1 hnd1
          refine ⟨hnd', fun b c => ?_⟩; rw [hmem b c]; simp only [List.mem_cons, Prod.mk.injEq]
          constructor
          · rintro ((⟨rfl, rfl⟩ | ha) | ⟨hlt, hc, hbf⟩)
            · exact Or.inr ⟨by omega, hc0_lt, husef⟩
            · exact Or.inl ha
            · exact Or.inr ⟨by omega, hc, hbf⟩
          · rintro (ha | ⟨hlt, hc, hbf⟩)
            · exact Or.inl (Or.inr ha)
            · by_cases heq : 3 * b + c = k
              · exact Or.inl (Or.inl ⟨by omega, by omega⟩)
              · exact Or.inr ⟨by omega, hc, hbf⟩
    obtain ⟨hvs_nd, hvs_mem⟩ := hcol_spec 15 [] (fun _ h => by simp at h) List.nodup_nil
    let Av : Finset (Fin 5 × Fin 3) := univ.filter fun bc =>
      ¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p bc.1) bc.2.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1)
    have hvs_eq_Av : vs.toFinset = Av.image (fun bc : Fin 5 × Fin 3 => (bc.1.1, bc.2.1)) := by
      ext ⟨b, c⟩; simp only [List.mem_toFinset, mem_image, Av, mem_filter, mem_univ, true_and, Prod.mk.injEq]
      rw [hvs_mem b c]; simp only [List.not_mem_nil, false_or]
      constructor
      · rintro ⟨hlt, hc, hbf⟩
        have hb : b < 5 := by omega
        refine ⟨(⟨b, hb⟩, ⟨c, hc⟩), ?_, rfl, rfl⟩
        rw [hinfos ⟨b, hb⟩, ← Bool.not_eq_true] at hbf
        dsimp only [FiveBlockCfg.p] at hbf ⊢
        rwa [usesVertPacked_iff (cfg.hB ⟨b, hb⟩).1 ⟨c, hc⟩ u.1] at hbf
      · rintro ⟨⟨b', c'⟩, hno, rfl, rfl⟩
        refine ⟨by omega, c'.2, ?_⟩
        rw [hinfos b', ← Bool.not_eq_true]
        dsimp only [FiveBlockCfg.p] at hno ⊢
        rw [usesVertPacked_iff (cfg.hB b').1 c' u.1]
        exact hno
    have hvs_len : vs.length = 10 := by
      have h1 : vs.length = vs.toFinset.card := (List.toFinset_card_of_nodup hvs_nd).symm
      rw [h1, hvs_eq_Av, card_image_of_injective _ (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2))]
      exact cfg.avail_total_at_u u
    -- Map Fin 10 ≃ Av via vs[i]
    have hvs_in_Av : ∀ i : Fin 10, ∃ bc ∈ Av, vs.getD i.1 (0, 0) = (bc.1.1, bc.2.1) := by
      intro i
      have hi : i.1 < vs.length := by omega
      have hget : vs.getD i.1 (0, 0) = vs[i.1] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      have hmem : vs[i.1] ∈ vs.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
      rw [hvs_eq_Av, mem_image] at hmem
      obtain ⟨bc, hbc, heq⟩ := hmem
      exact ⟨bc, hbc, hget.trans heq.symm⟩
    let toAv : Fin 10 → Fin 5 × Fin 3 := fun i => Classical.choose (hvs_in_Av i)
    have htoAv_spec : ∀ i : Fin 10, toAv i ∈ Av ∧ vs.getD i.1 (0, 0) = ((toAv i).1.1, (toAv i).2.1) :=
      fun i => Classical.choose_spec (hvs_in_Av i)
    have htoAv_inj : Function.Injective toAv := by
      intro i j heq
      have hi : i.1 < vs.length := by omega
      have hj : j.1 < vs.length := by omega
      have h1 : vs[i.1] = vs[j.1] := by
        have g1 : vs.getD i.1 (0, 0) = vs[i.1] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        have g2 : vs.getD j.1 (0, 0) = vs[j.1] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        rw [← g1, ← g2, (htoAv_spec i).2, (htoAv_spec j).2, heq]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hvs_nd).mp h1)
    have htoAv_surj : ∀ bc ∈ Av, ∃ i : Fin 10, toAv i = bc := by
      intro bc hbc
      have hmem : (bc.1.1, bc.2.1) ∈ vs := by
        rw [← List.mem_toFinset, hvs_eq_Av, mem_image]; exact ⟨bc, hbc, rfl⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      have hi10 : idx < 10 := by omega
      refine ⟨⟨idx, hi10⟩, ?_⟩
      have g := (htoAv_spec ⟨idx, hi10⟩).2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hget] at g
      simp only [Prod.mk.injEq] at g
      exact Prod.ext (Fin.ext g.1.symm) (Fin.ext g.2.symm)
    -- Relate isAdj in checkHallIndep to cfg.hasT1!
    let getV (k : ℕ) : ℕ × List (ℕ × ℕ) :=
      let (b, c) := vs.getD k (0, 0); (b, E19N21STS21.M.otherEdgesAvoidU (infos b) c u.1)
    let vOf (k : ℕ) : ℕ × List (ℕ × ℕ) := match k with
      | 0 => getV 0 | 1 => getV 1 | 2 => getV 2 | 3 => getV 3 | 4 => getV 4
      | 5 => getV 5 | 6 => getV 6 | 7 => getV 7 | 8 => getV 8 | _ => getV 9
    have hvOf_eq : ∀ i : Fin 10, vOf i.1 = ((toAv i).1.1, E19N21STS21.M.otherEdgesAvoidU (cfg.p (toAv i).1) (toAv i).2.1 u.1) := by
      intro i
      have hg : vOf i.1 = getV i.1 := by fin_cases i <;> rfl
      rw [hg]; dsimp only [getV]; rw [(htoAv_spec i).2, hinfos (toAv i).1]
    let isAdj (i j : ℕ) : Bool :=
      let (b1, l1) := vOf i; let (b2, l2) := vOf j
      !(Nat.beq b1 b2) && !(E19N21STS21.M.anyDisjPairs l1 l2)
    have hT1_implies_adj : ∀ i j : Fin 10, cfg.hasT1 u (toAv i).1 (toAv i).2 (toAv j).1 (toAv j).2 → isAdj i.1 j.1 = true := by
      intro i j ht
      have hne := cfg.hne_blk u (toAv i).1 (toAv i).2 (toAv j).1 (toAv j).2 ht
      have hall := (cfg.hT1_valid (toAv i).1 (toAv j).1 hne).1 (u, (toAv i).2, (toAv j).2) (mem_filter.mpr ⟨mem_univ _, ht⟩)
      dsimp only [isAdj]; rw [hvOf_eq i, hvOf_eq j]
      simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_decide, decide_eq_false_iff_not]
      refine ⟨fun h => hne (Fin.ext h), ?_⟩
      cases hd : E19N21STS21.M.anyDisjPairs (E19N21STS21.M.otherEdgesAvoidU (cfg.p (toAv i).1) (toAv i).2.1 u.1)
          (E19N21STS21.M.otherEdgesAvoidU (cfg.p (toAv j).1) (toAv j).2.1 u.1)
      · rfl
      · obtain ⟨⟨a1, b1⟩, h1, ⟨a2, b2⟩, h2, d1, d2, d3, d4⟩ := (anyDisjPairs_iff ..).mp hd
        obtain ⟨c1, hc1, e1, hbe1, rfl, rfl, hu1, hv1⟩ := (otherEdgesAvoidU_mem (cfg.hB _).1 (toAv i).2 u.1 a1 b1).mp h1
        obtain ⟨c2, hc2, e2, hbe2, rfl, rfl, hu2, hv2⟩ := (otherEdgesAvoidU_mem (cfg.hB _).1 (toAv j).2 u.1 a2 b2).mp h2
        have hde : E19N21STS21.M.edgesDisj e1.1 e2.1 = true := by unfold E19N21STS21.M.edgesDisj; simp [nat_beq_eq_decide, d1, d2, d3, d4]
        exact (hall.2.2 ⟨c1, hc1, e1, hbe1, hu1, hv1, c2, hc2, e2, hbe2, hu2, hv2, hde⟩).elim
    have hcnt_lt : E19N21STS21.M.hallCountN isAdj imask 10 0 < E19N21STS21.M.hallCountI imask 10 0 := hhall.2
    have hNeigh_spec : ∀ j k, E19N21STS21.M.hallHasNeighInI isAdj imask j k = true ↔ ∃ i < k, E19N21STS21.M.bitSet imask i = true ∧ isAdj i j = true := by
      intro j k
      induction k with
      | zero => simp [E19N21STS21.M.hallHasNeighInI]
      | succ k ih =>
        unfold E19N21STS21.M.hallHasNeighInI
        by_cases hc : (E19N21STS21.M.bitSet imask k && isAdj k j) = true
        · simp only [hc, ite_true, true_iff]
          simp only [Bool.and_eq_true] at hc
          exact ⟨k, Nat.lt_succ_self k, hc.1, hc.2⟩
        · have hcf := bool_eq_false_of_not_eq_true hc
          simp only [hcf, Bool.false_eq_true, ite_false, ih]
          constructor
          · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by omega, h1, h2⟩
          · rintro ⟨i, hi, h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact ⟨i, hlt, h1, h2⟩
            · rw [h1, h2] at hcf; simp at hcf
    have hCountI_spec : ∀ k acc, E19N21STS21.M.hallCountI imask k acc = acc + ((Finset.range k).filter fun i => E19N21STS21.M.bitSet imask i = true).card := by
      intro k
      induction k with
      | zero => intro acc; simp [E19N21STS21.M.hallCountI]
      | succ k ih =>
        intro acc; unfold E19N21STS21.M.hallCountI; simp only [nat_add_eq, ih, range_add_one, filter_insert]
        by_cases hb : E19N21STS21.M.bitSet imask k = true
        · simp [hb, card_insert_of_notMem, mem_filter, mem_range]; omega
        · have hbf := bool_eq_false_of_not_eq_true hb; simp [hbf]
    have hCountN_spec : ∀ k acc, E19N21STS21.M.hallCountN isAdj imask k acc = acc + ((Finset.range k).filter fun j => E19N21STS21.M.hallHasNeighInI isAdj imask j 10 = true).card := by
      intro k
      induction k with
      | zero => intro acc; simp [E19N21STS21.M.hallCountN]
      | succ k ih =>
        intro acc; unfold E19N21STS21.M.hallCountN; simp only [nat_add_eq, ih, range_add_one, filter_insert]
        by_cases hb : E19N21STS21.M.hallHasNeighInI isAdj imask k 10 = true
        · simp [hb, card_insert_of_notMem, mem_filter, mem_range]; omega
        · have hbf := bool_eq_false_of_not_eq_true hb; simp [hbf]
    -- Map I_fin10 injectively into N_fin10 via the perfect matching partner!
    let Ifin : Finset (Fin 10) := univ.filter fun i => E19N21STS21.M.bitSet imask i.1 = true
    let Nfin : Finset (Fin 10) := univ.filter fun j => E19N21STS21.M.hallHasNeighInI isAdj imask j.1 10 = true
    have hI_card : Ifin.card = E19N21STS21.M.hallCountI imask 10 0 := by
      rw [hCountI_spec, zero_add]
      have hbij : Ifin.image Fin.val = (Finset.range 10).filter fun i => E19N21STS21.M.bitSet imask i = true := by
        ext x; simp only [Ifin, mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨i.2, hi⟩
        · rintro ⟨hx, hb⟩; exact ⟨⟨x, hx⟩, hb, rfl⟩
      rw [← hbij, card_image_of_injective _ Fin.val_injective]
    have hN_card : Nfin.card = E19N21STS21.M.hallCountN isAdj imask 10 0 := by
      rw [hCountN_spec, zero_add]
      have hbij : Nfin.image Fin.val = (Finset.range 10).filter fun j => E19N21STS21.M.hallHasNeighInI isAdj imask j 10 = true := by
        ext x; simp only [Nfin, mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j.2, hj⟩
        · rintro ⟨hx, hb⟩; exact ⟨⟨x, hx⟩, hb, rfl⟩
      rw [← hbij, card_image_of_injective _ Fin.val_injective]
    have hp_exists : ∀ i : Fin 10, ∃ j : Fin 10, cfg.hasT1 u (toAv i).1 (toAv i).2 (toAv j).1 (toAv j).2 := by
      intro i
      obtain ⟨p0, hp0, _⟩ := cfg.hpm_exist u (toAv i).1 (toAv i).2 (mem_filter.mp (htoAv_spec i).1).2
      have hp0_Av : p0 ∈ Av := mem_filter.mpr ⟨mem_univ _, fun hex => cfg.hpm_none u p0.1 p0.2 hex (toAv i).1 (toAv i).2 ((cfg.hsym ..).mp hp0)⟩
      obtain ⟨j, hj⟩ := htoAv_surj p0 hp0_Av
      exact ⟨j, hj ▸ hp0⟩
    let mate : Fin 10 → Fin 10 := fun i => Classical.choose (hp_exists i)
    have hmate_spec : ∀ i : Fin 10, cfg.hasT1 u (toAv i).1 (toAv i).2 (toAv (mate i)).1 (toAv (mate i)).2 :=
      fun i => Classical.choose_spec (hp_exists i)
    have hmate_inj : Function.Injective mate := by
      intro i1 i2 heq
      have h1 := hmate_spec i1; have h2 := hmate_spec i2
      rw [heq] at h1
      obtain ⟨q0, _, huniq⟩ := cfg.hpm_exist u (toAv (mate i2)).1 (toAv (mate i2)).2 (mem_filter.mp (htoAv_spec (mate i2)).1).2
      have eq12 : toAv i1 = toAv i2 := (huniq (toAv i1) ((cfg.hsym ..).mp h1)).trans (huniq (toAv i2) ((cfg.hsym ..).mp h2)).symm
      exact htoAv_inj eq12
    have hsub : Ifin.image mate ⊆ Nfin := by
      intro j hj; obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      refine mem_filter.mpr ⟨mem_univ _, (hNeigh_spec _ 10).mpr ⟨i.1, i.2, (mem_filter.mp hi).2, hT1_implies_adj i (mate i) (hmate_spec i)⟩⟩
    have hle : Ifin.card ≤ Nfin.card := by
      rw [← card_image_of_injective Ifin hmate_inj]; exact card_le_card hsub
    omega

-- Refutation 4: [0,0,5,5,5] via cap_le_3_of_C4_hit_outside + cap_le_4_of_C4!
private lemma refute_00555 (cfg : FiveBlockCfg)
    (hm0 : cfg.m 0 = E19N21STS21.M.repOf 1)
    (hc01 : (cfg.T1Set 0 1).card = 0) (hc02 : (cfg.T1Set 0 2).card = 0) : False := by
  obtain ⟨hE, _, _, _, _, _, _, _, hC4_1, hP1c2, _⟩ := edge_props_all
  have hp0_eq : cfg.p 0 = E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (E19N21STS21.M.repOf 1)) := by unfold FiveBlockCfg.p; rw [hm0]
  have hB0 : IsColBlock (cfg.m 0) := cfg.hB 0
  have hC4 : E19N21STS21.M.hasC4Info (cfg.p 0) = true := hp0_eq ▸ hC4_1
  have hsz0 : E19N21STS21.M.infSz (cfg.p 0) = 5 := by
    have hv := validInfo_fields hB0.1
    dsimp only [FiveBlockCfg.p]
    have hpop : E19N21STS21.M.pop15 (cfg.m 0) = E19N21STS21.M.pop15 (E19N21STS21.M.infC0 (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (cfg.m 0)))) +
        E19N21STS21.M.pop15 (E19N21STS21.M.infC1 (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (cfg.m 0)))) + E19N21STS21.M.pop15 (E19N21STS21.M.infC2 (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (cfg.m 0)))) := by
      obtain ⟨_, hsum, hd01, hd02, hd12, _, _, _, _, _, _, _⟩ := hv
      set p0 := E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (cfg.m 0))
      have hm_lt := lt_32768_of_isValidMask hB0.1
      have hd01a := (masksDisj15_iff_all (by omega : E19N21STS21.M.infC0 p0 < 32768)).mp hd01
      have hd02a := (masksDisj15_iff_all (by omega : E19N21STS21.M.infC0 p0 < 32768)).mp hd02
      have hd12a := (masksDisj15_iff_all (by omega : E19N21STS21.M.infC1 p0 < 32768)).mp hd12
      have hd012 := disj_add_of_disj hd01a hd02a hd12a
      rw [pop15_eq_card, pop15_eq_card, pop15_eq_card, pop15_eq_card]
      have hdisj01 : Disjoint ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (E19N21STS21.M.infC0 p0) e = true)
          ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (E19N21STS21.M.infC1 p0) e = true) := by
        rw [disjoint_left]; intro e h1 h2
        have := hd01a e; rw [(mem_filter.mp h1).2, (mem_filter.mp h2).2] at this; simp at this
      have hdisj012 : Disjoint (((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (E19N21STS21.M.infC0 p0) e = true) ∪
          ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (E19N21STS21.M.infC1 p0) e = true))
          ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (E19N21STS21.M.infC2 p0) e = true) := by
        rw [disjoint_left]; intro e h1 h2
        rcases mem_union.mp h1 with h1' | h1'
        · have := hd02a e; rw [(mem_filter.mp h1').2, (mem_filter.mp h2).2] at this; simp at this
        · have := hd12a e; rw [(mem_filter.mp h1').2, (mem_filter.mp h2).2] at this; simp at this
      have hu : (Finset.range 15).filter (fun e => E19N21STS21.M.bitSet (cfg.m 0) e = true) =
          (((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (E19N21STS21.M.infC0 p0) e = true) ∪
           ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (E19N21STS21.M.infC1 p0) e = true)) ∪
          ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (E19N21STS21.M.infC2 p0) e = true) := by
        ext e; simp only [mem_filter, mem_range, mem_union]
        rw [← hsum, bitSet_add_disj hd012 e, bitSet_add_disj hd01a e]
        cases E19N21STS21.M.bitSet (E19N21STS21.M.infC0 p0) e <;> cases E19N21STS21.M.bitSet (E19N21STS21.M.infC1 p0) e <;> cases E19N21STS21.M.bitSet (E19N21STS21.M.infC2 p0) e <;> simp
      rw [hu, card_union_of_disjoint hdisj012, card_union_of_disjoint hdisj01]
    have hpop01 : E19N21STS21.M.pop15 (E19N21STS21.M.infC0 (cfg.p 0)) = 2 ∧ E19N21STS21.M.pop15 (E19N21STS21.M.infC1 (cfg.p 0)) = 2 := by
      unfold E19N21STS21.M.hasC4Info at hC4; simp only [Bool.and_eq_true, nat_beq_eq_decide, decide_eq_true_eq] at hC4; exact hC4
    have hpop2 : E19N21STS21.M.pop15 (E19N21STS21.M.infC2 (cfg.p 0)) = 1 := hp0_eq ▸ hP1c2
    dsimp only [FiveBlockCfg.p] at hpop01 hpop2
    rw [hv.2.2.2.2.2.1, hpop, hpop01.1, hpop01.2, hpop2]
  have hrow0 : (cfg.T1Set 0 3).card + (cfg.T1Set 0 4).card = 8 := by
    have hr := cfg.row_sum 0
    have her : (univ : Finset (Fin 5)).erase 0 = {1, 2, 3, 4} := by decide
    rw [her, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide), hc01, hc02, hsz0] at hr
    omega
  -- Find u ∈ S4 (covered by infC0 (cfg.p 0), size 4) NOT covered by infC2 (cfg.p 0) (size 2)!
  have hpop0 : ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (E19N21STS21.M.infC0 (cfg.p 0)) e = true).card = 2 := by
    rw [← pop15_eq_card]; unfold E19N21STS21.M.hasC4Info at hC4
    simp only [Bool.and_eq_true, nat_beq_eq_decide, decide_eq_true_eq] at hC4; exact hC4.1
  have hpop2 : ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (E19N21STS21.M.infC2 (cfg.p 0)) e = true).card = 1 := by
    rw [← pop15_eq_card]; exact hp0_eq ▸ hP1c2
  obtain ⟨e0a, e0b, he0ne, hE0⟩ := card_eq_two.mp hpop0
  obtain ⟨e2, hE2⟩ := card_eq_one.mp hpop2
  have hm0a := mem_filter.mp (hE0 ▸ show e0a ∈ ({e0a, e0b} : Finset ℕ) by simp)
  have hm0b := mem_filter.mp (hE0 ▸ show e0b ∈ ({e0a, e0b} : Finset ℕ) by simp)
  have hm2 := mem_filter.mp (hE2 ▸ show e2 ∈ ({e2} : Finset ℕ) by simp)
  let S4 : Finset (Fin 6) := {⟨E19N21STS21.M.edgeU e0a, by have := hE e0a (mem_range.mp hm0a.1); omega⟩,
    ⟨E19N21STS21.M.edgeV e0a, (hE e0a (mem_range.mp hm0a.1)).2.1⟩,
    ⟨E19N21STS21.M.edgeU e0b, by have := hE e0b (mem_range.mp hm0b.1); omega⟩,
    ⟨E19N21STS21.M.edgeV e0b, (hE e0b (mem_range.mp hm0b.1)).2.1⟩}
  let V2 : Finset (Fin 6) := {⟨E19N21STS21.M.edgeU e2, by have := hE e2 (mem_range.mp hm2.1); omega⟩,
    ⟨E19N21STS21.M.edgeV e2, (hE e2 (mem_range.mp hm2.1)).2.1⟩}
  have hS4_4 : S4.card = 4 := by
    have hd0 := hB0.2.1 0 e0a (mem_range.mp hm0a.1) e0b (mem_range.mp hm0b.1) he0ne hm0a.2 hm0b.2
    unfold E19N21STS21.M.edgesDisj at hd0
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_decide, decide_eq_false_iff_not] at hd0
    have ha := (hE e0a (mem_range.mp hm0a.1)).1; have hb := (hE e0b (mem_range.mp hm0b.1)).1
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or]; omega
    · simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or]; omega
  have hV2_le2 : V2.card ≤ 2 := card_le_two
  have hex_u : (S4 \ V2).Nonempty := by
    rw [← card_pos]; have := le_card_sdiff V2 S4; omega
  obtain ⟨u, hu⟩ := hex_u
  have huS4 : ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.infC0 (cfg.p 0)) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1) := by
    have h := (mem_sdiff.mp hu).1
    simp only [S4, mem_insert, mem_singleton, Fin.ext_iff] at h
    rcases h with h1 | h1 | h1 | h1
    · exact ⟨⟨e0a, mem_range.mp hm0a.1⟩, hm0a.2, Or.inl h1.symm⟩
    · exact ⟨⟨e0a, mem_range.mp hm0a.1⟩, hm0a.2, Or.inr h1.symm⟩
    · exact ⟨⟨e0b, mem_range.mp hm0b.1⟩, hm0b.2, Or.inl h1.symm⟩
    · exact ⟨⟨e0b, mem_range.mp hm0b.1⟩, hm0b.2, Or.inr h1.symm⟩
  have hu_not_c2 : ¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (cfg.p 0) (2 : Fin 3).1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1) := by
    rintro ⟨e, hbe, huv⟩
    have he_eq : e.1 = e2 := by
      have : e.1 ∈ ({e2} : Finset ℕ) := hE2 ▸ mem_filter.mpr ⟨mem_range.mpr e.2, hbe⟩
      exact mem_singleton.mp this
    rw [he_eq] at huv
    apply (mem_sdiff.mp hu).2
    simp only [V2, mem_insert, mem_singleton, Fin.ext_iff]
    rcases huv with h | h; exact Or.inl h.symm; exact Or.inr h.symm
  -- (u, 0, 2) must be matched to some (j, cj) with j ∈ {3, 4}!
  obtain ⟨⟨j, cj⟩, ht, _⟩ := cfg.hpm_exist u 0 2 hu_not_c2
  have hj0 : j ≠ 0 := (cfg.hne_blk u 0 2 j cj ht).symm
  have hj1 : j ≠ 1 := fun h => by
    subst h
    have hm : (u, 2, cj) ∈ cfg.T1Set 0 1 := mem_filter.mpr ⟨mem_univ _, ht⟩
    have hpos : 0 < (cfg.T1Set 0 1).card := card_pos.mpr ⟨_, hm⟩; omega
  have hj2 : j ≠ 2 := fun h => by
    subst h
    have hm : (u, 2, cj) ∈ cfg.T1Set 0 2 := mem_filter.mpr ⟨mem_univ _, ht⟩
    have hpos : 0 < (cfg.T1Set 0 2).card := card_pos.mpr ⟨_, hm⟩; omega
  have hj34 : j = 3 ∨ j = 4 := by fin_cases j <;> simp_all
  have hle4_3 : (cfg.T1Set 0 3).card ≤ 4 := by
    rw [cfg.T1Set_card_symm 0 3]; exact (T1Valid_C4 hB0 hC4 (cfg.hT1_valid 3 0 (by decide))).1
  have hle4_4 : (cfg.T1Set 0 4).card ≤ 4 := by
    rw [cfg.T1Set_card_symm 0 4]; exact (T1Valid_C4 hB0 hC4 (cfg.hT1_valid 4 0 (by decide))).1
  rcases hj34 with rfl | rfl
  · have hle3 : (cfg.T1Set 0 3).card ≤ 3 := by
      rw [cfg.T1Set_card_symm 0 3]
      exact (T1Valid_C4 hB0 hC4 (cfg.hT1_valid 3 0 (by decide))).2
        ⟨(u, cj, 2), mem_filter.mpr ⟨mem_univ _, (cfg.hsym ..).mp ht⟩, rfl, huS4⟩
    omega
  · have hle3 : (cfg.T1Set 0 4).card ≤ 3 := by
      rw [cfg.T1Set_card_symm 0 4]
      exact (T1Valid_C4 hB0 hC4 (cfg.hT1_valid 4 0 (by decide))).2
        ⟨(u, cj, 2), mem_filter.mpr ⟨mem_univ _, (cfg.hsym ..).mp ht⟩, rfl, huS4⟩
    omega

-- Section 3B: Orbit degree-signature invariance, checkLeafFast_sound, scanRem3_sound, FiveBlockCfg.absurd, exists_m6_sts21

private def degInMask (m : ℕ) (u : Fin 6) : ℕ :=
  ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet m e = true ∧ (E19N21STS21.M.edgeU e = u.1 ∨ E19N21STS21.M.edgeV e = u.1)).card

private def countDegInMask (m d : ℕ) : ℕ :=
  ((univ : Finset (Fin 6)).filter fun u => degInMask m u = d).card

private def degSig (m : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (countDegInMask m 0, countDegInMask m 1, countDegInMask m 2, countDegInMask m 3)

private lemma degInMask_applyVPMask {vp m : ℕ} (hvp : E19N21STS21.M.isPerm6 vp = true) (hm : E19N21STS21.M.isValidMask m = true) (u : Fin 6) :
    degInMask (E19N21STS21.M.applyVPMask vp (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m))) (E19N21STS21.perm6Of vp hvp u) = degInMask m u := by
  obtain ⟨hE, hP, _, _⟩ := edge_props_all
  let π := E19N21STS21.perm6Of vp hvp
  let mapE : ℕ → ℕ := fun e => E19N21STS21.M.edgeIdx (E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeU e)) (E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeV e))
  let S := (Finset.range 15).filter fun e => E19N21STS21.M.bitSet m e = true ∧ (E19N21STS21.M.edgeU e = u.1 ∨ E19N21STS21.M.edgeV e = u.1)
  let S' := (Finset.range 15).filter fun e' =>
    E19N21STS21.M.bitSet (E19N21STS21.M.applyVPMask vp (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m))) e' = true ∧ (E19N21STS21.M.edgeU e' = (π u).1 ∨ E19N21STS21.M.edgeV e' = (π u).1)
  show S'.card = S.card
  have hinj : Set.InjOn mapE (S : Set ℕ) := fun e1 h1 e2 h2 heq =>
    perm6_edge_inj hvp (mem_range.mp (mem_filter.mp h1).1) (mem_range.mp (mem_filter.mp h2).1) heq
  have himg : S.image mapE = S' := by
    ext e'; simp only [S, S', mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨e, ⟨he, hbm, huv⟩, rfl⟩
      obtain ⟨huv_e, hv_e, _, _⟩ := hE e he
      have hu_e : E19N21STS21.M.edgeU e < 6 := by omega
      have hne_e : E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeU e) ≠ E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeV e) := fun h => by
        have := congrArg Fin.val (π.injective (Fin.ext (a := π ⟨E19N21STS21.M.edgeU e, hu_e⟩) (b := π ⟨E19N21STS21.M.edgeV e, hv_e⟩) h))
        dsimp at this; omega
      have he'_lt : mapE e < 15 := (hP (E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeU e)) (π ⟨E19N21STS21.M.edgeU e, hu_e⟩).2 (E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeV e)) (π ⟨E19N21STS21.M.edgeV e, hv_e⟩).2 hne_e).1
      refine ⟨he'_lt, (applyVPMask_bitSet hvp hm (mapE e)).mpr ⟨e, he, hbm, rfl⟩, ?_⟩
      simpa [π, perm6Of_val] using (perm6_edge_hits_iff hvp he u).mpr huv
    · rintro ⟨_, hbm', huv'⟩
      obtain ⟨e, he, hbm, heq⟩ := (applyVPMask_bitSet hvp hm e').mp hbm'
      rw [← heq] at huv'
      have huv : E19N21STS21.M.edgeU e = u.1 ∨ E19N21STS21.M.edgeV e = u.1 :=
        (perm6_edge_hits_iff hvp he u).mp (by simpa [π, perm6Of_val] using huv')
      exact ⟨e, ⟨he, hbm, huv⟩, heq⟩
  rw [← himg, card_image_of_injOn hinj]

private lemma degSig_applyVPMask {vp m : ℕ} (hvp : E19N21STS21.M.isPerm6 vp = true) (hm : E19N21STS21.M.isValidMask m = true) :
    degSig (E19N21STS21.M.applyVPMask vp (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m))) = degSig m := by
  let π := E19N21STS21.perm6Of vp hvp
  have hcnt : ∀ d, countDegInMask (E19N21STS21.M.applyVPMask vp (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m))) d = countDegInMask m d := by
    intro d
    let A := (univ : Finset (Fin 6)).filter fun u => degInMask m u = d
    let B := (univ : Finset (Fin 6)).filter fun u' => degInMask (E19N21STS21.M.applyVPMask vp (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m))) u' = d
    show B.card = A.card
    have himg : A.image π = B := by
      ext u'; simp only [A, B, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨u, hdu, rfl⟩; rw [degInMask_applyVPMask hvp hm u]; exact hdu
      · intro hdu'
        refine ⟨π.symm u', ?_, π.apply_symm_apply u'⟩
        have := degInMask_applyVPMask hvp hm (π.symm u')
        dsimp only [π] at this ⊢; rw [Equiv.apply_symm_apply] at this; exact this.symm.trans hdu'
    rw [← himg, card_image_of_injective A π.injective]
  simp only [degSig, hcnt]

private def degInMaskB (m u : ℕ) : ℕ :=
  ((List.range 15).filter fun e => E19N21STS21.M.bitSet m e && (Nat.beq (E19N21STS21.M.edgeU e) u || Nat.beq (E19N21STS21.M.edgeV e) u)).length

private def countDegInMaskB (m d : ℕ) : ℕ :=
  ((List.range 6).filter fun u => Nat.beq (degInMaskB m u) d).length

private def degSigB (m : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (countDegInMaskB m 0, countDegInMaskB m 1, countDegInMaskB m 2, countDegInMaskB m 3)

private lemma degInMask_eq_B (m : ℕ) (u : Fin 6) : degInMask m u = degInMaskB m u.1 := by
  unfold degInMask degInMaskB
  have hnd : ((List.range 15).filter fun e => E19N21STS21.M.bitSet m e && (Nat.beq (E19N21STS21.M.edgeU e) u.1 || Nat.beq (E19N21STS21.M.edgeV e) u.1)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext e
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, mem_filter, mem_range,
    Bool.and_eq_true, Bool.or_eq_true, nat_beq_eq_decide, decide_eq_true_eq]

private lemma degSig_eq_B (m : ℕ) : degSig m = degSigB m := by
  have hcnt : ∀ d, countDegInMask m d = countDegInMaskB m d := fun d => by
    unfold countDegInMask countDegInMaskB
    have hnd : ((List.range 6).filter fun u => Nat.beq (degInMaskB m u) d).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnd]
    have himg : ((univ : Finset (Fin 6)).filter fun u => degInMask m u = d).image Fin.val =
        ((List.range 6).filter fun u => Nat.beq (degInMaskB m u) d).toFinset := by
      ext x; simp only [mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset,
        List.mem_filter, List.mem_range, nat_beq_eq_decide, decide_eq_true_eq]
      constructor
      · rintro ⟨u, hdu, rfl⟩; exact ⟨u.2, by rw [← degInMask_eq_B]; exact hdu⟩
      · rintro ⟨hx, hdx⟩; exact ⟨⟨x, hx⟩, by rw [degInMask_eq_B]; exact hdx, rfl⟩
    rw [← himg, card_image_of_injective _ Fin.val_injective]
  simp only [degSig, degSigB, hcnt]

private lemma degSig_repOf_inj {r1 r2 : ℕ} (h1 : r1 < 12) (h2 : r2 < 12)
    (heq : degSig (E19N21STS21.M.repOf r1) = degSig (E19N21STS21.M.repOf r2)) : r1 = r2 := by
  rw [degSig_eq_B, degSig_eq_B] at heq
  interval_cases r1 <;> interval_cases r2 <;>
  first | rfl | (exfalso; revert heq; decide +kernel)

private lemma infRi_applyVPMask {vp m : ℕ} (hvp : E19N21STS21.M.isPerm6 vp = true) (hB : IsColBlock m) :
    let m' := E19N21STS21.M.applyVPMask vp (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m))
    E19N21STS21.M.infRi (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m')) = E19N21STS21.M.infRi (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m)) := by
  set m' := E19N21STS21.M.applyVPMask vp (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m))
  have hB' : IsColBlock m' := (IsColBlock_perm hvp hB).1
  obtain ⟨_, _, _, _, _, _, _, hri1, hvp1, _, hrep1, _⟩ := validInfo_fields hB.1
  obtain ⟨_, _, _, _, _, _, _, hri2, hvp2, _, hrep2, _⟩ := validInfo_fields hB'.1
  have hsig1 : degSig (E19N21STS21.M.repOf (E19N21STS21.M.infRi (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m)))) = degSig m := by
    rw [← hrep1]; exact degSig_applyVPMask hvp1 hB.1
  have hsig2 : degSig (E19N21STS21.M.repOf (E19N21STS21.M.infRi (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m')))) = degSig m' := by
    rw [← hrep2]; exact degSig_applyVPMask hvp2 hB'.1
  have hsig12 : degSig m' = degSig m := degSig_applyVPMask hvp hB.1
  exact degSig_repOf_inj hri2 hri1 (hsig2.trans (hsig12.trans hsig1.symm))

private lemma pop15_applyVPMask {vp m : ℕ} (hvp : E19N21STS21.M.isPerm6 vp = true) (hm : E19N21STS21.M.isValidMask m = true) :
    E19N21STS21.M.pop15 (E19N21STS21.M.applyVPMask vp (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m))) = E19N21STS21.M.pop15 m := by
  obtain ⟨hE, hP, _, _⟩ := edge_props_all
  let π := E19N21STS21.perm6Of vp hvp
  let mapE : ℕ → ℕ := fun e => E19N21STS21.M.edgeIdx (E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeU e)) (E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeV e))
  rw [pop15_eq_card, pop15_eq_card]
  let S := (Finset.range 15).filter fun e => E19N21STS21.M.bitSet m e = true
  let S' := (Finset.range 15).filter fun e' => E19N21STS21.M.bitSet (E19N21STS21.M.applyVPMask vp (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m))) e' = true
  show S'.card = S.card
  have hinj : Set.InjOn mapE (S : Set ℕ) := fun e1 h1 e2 h2 heq =>
    perm6_edge_inj hvp (mem_range.mp (mem_filter.mp h1).1) (mem_range.mp (mem_filter.mp h2).1) heq
  have himg : S.image mapE = S' := by
    ext e'; simp only [S, S', mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨e, ⟨he, hbm⟩, rfl⟩
      obtain ⟨huv_e, hv_e, _, _⟩ := hE e he
      have hu_e : E19N21STS21.M.edgeU e < 6 := by omega
      have hne_e : E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeU e) ≠ E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeV e) := fun h => by
        have := congrArg Fin.val (π.injective (Fin.ext (a := π ⟨E19N21STS21.M.edgeU e, hu_e⟩) (b := π ⟨E19N21STS21.M.edgeV e, hv_e⟩) h))
        dsimp at this; omega
      exact ⟨(hP (E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeU e)) (π ⟨E19N21STS21.M.edgeU e, hu_e⟩).2 (E19N21STS21.M.vpApply vp (E19N21STS21.M.edgeV e)) (π ⟨E19N21STS21.M.edgeV e, hv_e⟩).2 hne_e).1,
        (applyVPMask_bitSet hvp hm (mapE e)).mpr ⟨e, he, hbm, rfl⟩⟩
    · rintro ⟨_, hbm'⟩
      obtain ⟨e, he, hbm, heq⟩ := (applyVPMask_bitSet hvp hm e').mp hbm'
      exact ⟨e, ⟨he, hbm⟩, heq⟩
  rw [← himg, card_image_of_injOn hinj]

private lemma infSz_eq_rep_pop {m : ℕ} (hm : E19N21STS21.M.isValidMask m = true) :
    E19N21STS21.M.infSz (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m)) = E19N21STS21.M.pop15 (E19N21STS21.M.repOf (E19N21STS21.M.infRi (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m)))) := by
  obtain ⟨_, _, _, _, _, hsz, _, _, hvp, _, hrep, _⟩ := validInfo_fields hm
  rw [hsz, ← hrep, pop15_applyVPMask hvp hm]

private lemma pop15_repOf_anti {r1 r2 : ℕ} (h1 : r1 < 12) (h2 : r2 < 12) (hle : r1 ≤ r2) :
    E19N21STS21.M.pop15 (E19N21STS21.M.repOf r2) ≤ E19N21STS21.M.pop15 (E19N21STS21.M.repOf r1) := by
  interval_cases r1 <;> interval_cases r2 <;>
  first | omega | decide

private lemma infSz_anti_ri {m1 m2 : ℕ} (hm1 : E19N21STS21.M.isValidMask m1 = true) (hm2 : E19N21STS21.M.isValidMask m2 = true)
    (hle : E19N21STS21.M.infRi (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m1)) ≤ E19N21STS21.M.infRi (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m2))) :
    E19N21STS21.M.infSz (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m2)) ≤ E19N21STS21.M.infSz (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m1)) := by
  rw [infSz_eq_rep_pop hm1, infSz_eq_rep_pop hm2]
  exact pop15_repOf_anti (validInfo_fields hm1).2.2.2.2.2.2.2.1 (validInfo_fields hm2).2.2.2.2.2.2.2.1 hle

private lemma rep_invVP_eq_id {ri0 : ℕ} (hri0 : ri0 < 8) :
    E19N21STS21.M.infInvVP (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (E19N21STS21.M.repOf ri0))) = 181896 := by
  interval_cases ri0 <;> decide +kernel

private def repInfoVal (ri0 : ℕ) : ℕ :=
  match ri0 with
  | 0 => 87705943667367458187656853147811584675690808672292
  | 1 => 89532820665030425998796320449980995225826950709284
  | 2 => 89647000478430552188721861040411564791019415339044
  | 3 => 91085666152652816147862104803961798817387422711844
  | 4 => 62358024593770741247914479434923236092796412625552
  | 5 => 91473877524966569756584256622680525366546644631588
  | 6 => 91542385414212385070137963044353333505450179624961
  | _ => 92570003752964663868487283689975681706331639709697

private lemma rep_info_eq (ri0 : ℕ) (hri0 : ri0 < 8) :
    E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (E19N21STS21.M.repOf ri0)) = repInfoVal ri0 := by
  interval_cases ri0 <;> decide +kernel

private lemma rep_sz_eq_5_imp {ri0 : ℕ} (hri0 : ri0 < 8)
    (hsz : E19N21STS21.M.pop15 (E19N21STS21.M.repOf ri0) = 5) : ri0 = 1 := by
  interval_cases ri0 <;> first | rfl | (exfalso; revert hsz; decide)

private lemma rep_sz_le_2_of_ge_8 {ri : ℕ} (hri : ri < 12) (hge : 8 ≤ ri) :
    E19N21STS21.M.pop15 (E19N21STS21.M.repOf ri) ≤ 2 := by
  interval_cases ri <;> first | omega | decide

private lemma vpApply_id (a : ℕ) (ha : a < 6) : E19N21STS21.M.vpApply 181896 a = a := by
  interval_cases a <;> decide

private lemma applyVPMask_id {m : ℕ} (hm : E19N21STS21.M.isValidMask m = true) :
    E19N21STS21.M.applyVPMask 181896 (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m)) = m := by
  obtain ⟨hE, _, _, _⟩ := edge_props_all
  have hvp : E19N21STS21.M.isPerm6 181896 = true := by decide
  apply eq_of_bitSet_eq; intro e'
  apply Bool.eq_iff_iff.mpr
  rw [applyVPMask_bitSet hvp hm e']
  constructor
  · rintro ⟨e, he, hbe, rfl⟩
    obtain ⟨huv, hv, hidx, _⟩ := hE e he
    rw [vpApply_id (E19N21STS21.M.edgeU e) (by omega), vpApply_id (E19N21STS21.M.edgeV e) hv, hidx]; exact hbe
  · intro hbe
    have he' : e' < 15 := by
      by_contra hge
      have := bitSet_false_of_lt_two_pow (k := 15) (lt_32768_of_isValidMask hm) (by omega : 15 ≤ e')
      rw [this] at hbe; exact Bool.noConfusion hbe
    obtain ⟨huv, hv, hidx, _⟩ := hE e' he'
    exact ⟨e', he', hbe, by rw [vpApply_id (E19N21STS21.M.edgeU e') (by omega), vpApply_id (E19N21STS21.M.edgeV e') hv, hidx]⟩

private lemma getCDFast_rep_eq {ri0 m2 : ℕ} (hri0 : ri0 < 8) (hm2 : E19N21STS21.M.isValidMask m2 = true) :
    E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (E19N21STS21.M.repOf ri0)))) (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m2)) =
    E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId m2) := by
  have hrep_v : E19N21STS21.M.isValidMask (E19N21STS21.M.repOf ri0) = true := (edge_props_all.2.2.1 ri0 (by omega)).1
  obtain ⟨_, _, _, _, _, _, _, _, _, hinvE, _, _⟩ := validInfo_fields hrep_v
  obtain ⟨_, _, _, _, _, _, hes2, _, _, _, _, _⟩ := validInfo_fields hm2
  obtain ⟨h1_es2, _, _, _⟩ := esMatchesMaskGo_edges m2 _ _ 0 hes2
  unfold E19N21STS21.M.getCDFast
  rw [applyEPermPackedGo_eq_applyVPEsGo hinvE h1_es2]
  change E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (E19N21STS21.M.applyVPMask (E19N21STS21.M.infInvVP (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (E19N21STS21.M.repOf ri0)))) (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId m2)))) = _
  rw [rep_invVP_eq_id hri0, applyVPMask_id hm2]

private lemma checkLeafFast_sound (cfg : FiveBlockCfg) {ri0 : ℕ} (hri0 : ri0 < 8)
    (hm0 : cfg.m 0 = E19N21STS21.M.repOf ri0)
    (hchk : E19N21STS21.M.checkLeafFast (cfg.m 0) (cfg.m 1) (cfg.m 2) (cfg.m 3) (cfg.m 4)
      (cfg.p 0) (cfg.p 1) (cfg.p 2) (cfg.p 3) (cfg.p 4)
      (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1)))
      (E19N21STS21.M.infInvE (cfg.p 2)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 2)))
      (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1)))
      (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 2)))
      (E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) (cfg.p 2))
      (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 3)))
      (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 4))) = true) : False := by
  have hri0_eq : E19N21STS21.M.infRi (cfg.p 0) = ri0 := by
    unfold FiveBlockCfg.p; rw [hm0]; exact (edge_props_all.2.2.1 ri0 (by omega)).2.1
  have hcd0 : ∀ j : Fin 5, j ≠ 0 →
      E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m j)) =
      E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 0)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 0))) (cfg.p j) := fun j _ => by
    unfold FiveBlockCfg.p; rw [hm0, (edge_props_all.2.2.1 ri0 (by omega)).2.1]
    exact (getCDFast_rep_eq hri0 (cfg.hB j).1).symm
  -- Pairwise cap and disj facts for all 10 pairs
  have hpair : ∀ i j : Fin 5, i ≠ j →
      let cd := E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p i)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p i))) (cfg.p j)
      (cfg.T1Set i j).card ≤ cd % 16 ∧
      (∀ u : Fin 6, E19N21STS21.M.isDisjAtU (E19N21STS21.M.infInvVP (cfg.p i)) cd u.1 = true → ∀ ci cj, ¬ T1Allowed (cfg.m i) (cfg.m j) u ci cj) := by
    intro i j hij
    obtain ⟨_, hcap, hdisj⟩ := cap_and_disj_sound (cfg.hB i) (cfg.hB j) (cfg.hdisj i j hij)
    exact ⟨hcap (cfg.T1Set i j) (cfg.hT1_valid i j hij), hdisj⟩
  have hr0 := cfg.row_sum 0; have hr1 := cfg.row_sum 1; have hr2 := cfg.row_sum 2
  have hr3 := cfg.row_sum 3; have hr4 := cfg.row_sum 4
  have hsum0 : (cfg.T1Set 0 1).card + (cfg.T1Set 0 2).card + (cfg.T1Set 0 3).card + (cfg.T1Set 0 4).card = 18 - 2 * E19N21STS21.M.infSz (cfg.p 0) := by
    have her : (univ : Finset (Fin 5)).erase 0 = {1, 2, 3, 4} := by decide
    rw [her, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)] at hr0; omega
  have hsum1 : (cfg.T1Set 0 1).card + (cfg.T1Set 1 2).card + (cfg.T1Set 1 3).card + (cfg.T1Set 1 4).card = 18 - 2 * E19N21STS21.M.infSz (cfg.p 1) := by
    have her : (univ : Finset (Fin 5)).erase 1 = {0, 2, 3, 4} := by decide
    rw [her, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide), cfg.T1Set_card_symm 1 0] at hr1; omega
  have hsum2 : (cfg.T1Set 0 2).card + (cfg.T1Set 1 2).card + (cfg.T1Set 2 3).card + (cfg.T1Set 2 4).card = 18 - 2 * E19N21STS21.M.infSz (cfg.p 2) := by
    have her : (univ : Finset (Fin 5)).erase 2 = {0, 1, 3, 4} := by decide
    rw [her, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide),
      cfg.T1Set_card_symm 2 0, cfg.T1Set_card_symm 2 1] at hr2; omega
  have hsum3 : (cfg.T1Set 0 3).card + (cfg.T1Set 1 3).card + (cfg.T1Set 2 3).card + (cfg.T1Set 3 4).card = 18 - 2 * E19N21STS21.M.infSz (cfg.p 3) := by
    have her : (univ : Finset (Fin 5)).erase 3 = {0, 1, 2, 4} := by decide
    rw [her, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide),
      cfg.T1Set_card_symm 3 0, cfg.T1Set_card_symm 3 1, cfg.T1Set_card_symm 3 2] at hr3; omega
  have hsum4 : (cfg.T1Set 0 4).card + (cfg.T1Set 1 4).card + (cfg.T1Set 2 4).card + (cfg.T1Set 3 4).card = 18 - 2 * E19N21STS21.M.infSz (cfg.p 4) := by
    have her : (univ : Finset (Fin 5)).erase 4 = {0, 1, 2, 3} := by decide
    rw [her, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide),
      cfg.T1Set_card_symm 4 0, cfg.T1Set_card_symm 4 1, cfg.T1Set_card_symm 4 2, cfg.T1Set_card_symm 4 3] at hr4; omega
  set cd01 := E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1))
  set cd02 := E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 2))
  set cd03 := E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 3))
  set cd04 := E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 4))
  set cd12 := E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) (cfg.p 2)
  set cd13 := E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) (cfg.p 3)
  set cd14 := E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) (cfg.p 4)
  set cd23 := E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 2)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 2))) (cfg.p 3)
  set cd24 := E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 2)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 2))) (cfg.p 4)
  set cd34 := E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 3)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 3))) (cfg.p 4)
  have hp01 := hpair 0 1 (by decide); rw [← hcd0 1 (by decide)] at hp01
  have hp02 := hpair 0 2 (by decide); rw [← hcd0 2 (by decide)] at hp02
  have hp03 := hpair 0 3 (by decide); rw [← hcd0 3 (by decide)] at hp03
  have hp04 := hpair 0 4 (by decide); rw [← hcd0 4 (by decide)] at hp04
  have hp12 := hpair 1 2 (by decide); have hp13 := hpair 1 3 (by decide); have hp14 := hpair 1 4 (by decide)
  have hp23 := hpair 2 3 (by decide); have hp24 := hpair 2 4 (by decide); have hp34 := hpair 3 4 (by decide)
  unfold E19N21STS21.M.checkLeafFast at hchk
  simp only [nat_mod_eq, nat_sub_eq, nat_mul_eq] at hchk
  change (if (Nat.beq (E19N21STS21.M.infSz (cfg.p 0)) 5 && Nat.beq (E19N21STS21.M.infSz (cfg.p 1)) 5 && Nat.beq (E19N21STS21.M.infSz (cfg.p 2)) 5 &&
      Nat.beq (cfg.m 3) 0 && Nat.beq (cfg.m 4) 0 && Nat.beq (cd01 % 16) 0 && Nat.beq (cd02 % 16) 0) = true then true else
      if Nat.blt (cd01 % 16 + cd02 % 16 + cd03 % 16 + cd04 % 16) (18 - 2 * E19N21STS21.M.infSz (cfg.p 0)) = true then true else
      if Nat.blt (cd01 % 16 + cd12 % 16 + cd13 % 16 + cd14 % 16) (18 - 2 * E19N21STS21.M.infSz (cfg.p 1)) = true then true else
      if Nat.blt (cd02 % 16 + cd12 % 16 + cd23 % 16 + cd24 % 16) (18 - 2 * E19N21STS21.M.infSz (cfg.p 2)) = true then true else
      if E19N21STS21.M.farkas01Refutes (18 - 2 * E19N21STS21.M.infSz (cfg.p 0)) (18 - 2 * E19N21STS21.M.infSz (cfg.p 1))
          (18 - 2 * E19N21STS21.M.infSz (cfg.p 2)) (18 - 2 * E19N21STS21.M.infSz (cfg.p 3)) (18 - 2 * E19N21STS21.M.infSz (cfg.p 4))
          (cd01 % 16) (cd02 % 16) (cd03 % 16) (cd04 % 16) (cd12 % 16) (cd13 % 16) (cd14 % 16)
          (cd23 % 16) (cd24 % 16) (cd34 % 16) = true then true else
      if E19N21STS21.M.indep6Refutes (cfg.p 0) (cfg.p 1) (cfg.p 2) (cfg.p 3) (cfg.p 4)
          cd01 cd02 cd03 cd04 cd12 cd13 cd14 cd23 cd24 cd34 = true then true else
      E19N21STS21.M.checkHallIndep (cfg.p 0) (cfg.p 1) (cfg.p 2) (cfg.p 3) (cfg.p 4) (cfg.m 0) (cfg.m 1) (cfg.m 2) (cfg.m 3)) = true at hchk
  by_cases h555 : (Nat.beq (E19N21STS21.M.infSz (cfg.p 0)) 5 && Nat.beq (E19N21STS21.M.infSz (cfg.p 1)) 5 && Nat.beq (E19N21STS21.M.infSz (cfg.p 2)) 5 &&
      Nat.beq (cfg.m 3) 0 && Nat.beq (cfg.m 4) 0 && Nat.beq (cd01 % 16) 0 && Nat.beq (cd02 % 16) 0) = true
  · simp only [Bool.and_eq_true, nat_beq_eq_decide, decide_eq_true_eq] at h555
    have hs0_5 : E19N21STS21.M.pop15 (E19N21STS21.M.repOf ri0) = 5 := by
      have := infSz_eq_rep_pop (cfg.hB 0).1
      dsimp only [FiveBlockCfg.p] at hri0_eq
      rw [hri0_eq] at this; rw [← this]; exact h555.1.1.1.1.1.1
    have hri1 : ri0 = 1 := rep_sz_eq_5_imp hri0 hs0_5
    have hc01 : (cfg.T1Set 0 1).card = 0 := by have := hp01.1; omega
    have hc02 : (cfg.T1Set 0 2).card = 0 := by have := hp02.1; omega
    exact refute_00555 cfg (by rw [hm0, hri1]) hc01 hc02
  · have h555f := bool_eq_false_of_not_eq_true h555
    simp only [h555f, Bool.false_eq_true, ite_false] at hchk
    by_cases hr0b : Nat.blt (cd01 % 16 + cd02 % 16 + cd03 % 16 + cd04 % 16) (18 - 2 * E19N21STS21.M.infSz (cfg.p 0)) = true
    · rw [nat_blt_eq_decide, decide_eq_true_eq] at hr0b
      have := hp01.1; have := hp02.1; have := hp03.1; have := hp04.1; omega
    · have hr0bf := bool_eq_false_of_not_eq_true hr0b
      simp only [hr0bf, Bool.false_eq_true, ite_false] at hchk
      by_cases hr1b : Nat.blt (cd01 % 16 + cd12 % 16 + cd13 % 16 + cd14 % 16) (18 - 2 * E19N21STS21.M.infSz (cfg.p 1)) = true
      · rw [nat_blt_eq_decide, decide_eq_true_eq] at hr1b
        have := hp01.1; have := hp12.1; have := hp13.1; have := hp14.1; omega
      · have hr1bf := bool_eq_false_of_not_eq_true hr1b
        simp only [hr1bf, Bool.false_eq_true, ite_false] at hchk
        by_cases hr2b : Nat.blt (cd02 % 16 + cd12 % 16 + cd23 % 16 + cd24 % 16) (18 - 2 * E19N21STS21.M.infSz (cfg.p 2)) = true
        · rw [nat_blt_eq_decide, decide_eq_true_eq] at hr2b
          have := hp02.1; have := hp12.1; have := hp23.1; have := hp24.1; omega
        · have hr2bf := bool_eq_false_of_not_eq_true hr2b
          simp only [hr2bf, Bool.false_eq_true, ite_false] at hchk
          by_cases hfk : E19N21STS21.M.farkas01Refutes (18 - 2 * E19N21STS21.M.infSz (cfg.p 0)) (18 - 2 * E19N21STS21.M.infSz (cfg.p 1))
              (18 - 2 * E19N21STS21.M.infSz (cfg.p 2)) (18 - 2 * E19N21STS21.M.infSz (cfg.p 3)) (18 - 2 * E19N21STS21.M.infSz (cfg.p 4))
              (cd01 % 16) (cd02 % 16) (cd03 % 16) (cd04 % 16) (cd12 % 16) (cd13 % 16) (cd14 % 16)
              (cd23 % 16) (cd24 % 16) (cd34 % 16) = true
          · exact farkas01_sound hsum0 hsum1 hsum2 hsum3 hsum4
              hp01.1 hp02.1 hp03.1 hp04.1 hp12.1 hp13.1 hp14.1 hp23.1 hp24.1 hp34.1 hfk
          · have hfkf := bool_eq_false_of_not_eq_true hfk
            simp only [hfkf, Bool.false_eq_true, ite_false] at hchk
            by_cases hind : E19N21STS21.M.indep6Refutes (cfg.p 0) (cfg.p 1) (cfg.p 2) (cfg.p 3) (cfg.p 4)
                cd01 cd02 cd03 cd04 cd12 cd13 cd14 cd23 cd24 cd34 = true
            · exact indep6_sound cfg hp01.2 hp02.2 hp03.2 hp04.2 hp12.2 hp13.2 hp14.2 hp23.2 hp24.2 hp34.2 hind
            · have hindf := bool_eq_false_of_not_eq_true hind
              simp only [hindf, Bool.false_eq_true, ite_false] at hchk
              exact hallIndep_sound cfg hchk

private lemma exists_sublist_of_mask :
    ∀ (L : List ℕ), L.Nodup → (∀ pw ∈ L, ∃ e < 15, pw = 2 ^ e) →
      ∀ (m : ℕ), m < 32768 → (∀ e < 15, E19N21STS21.M.bitSet m e = true → 2 ^ e ∈ L) →
        ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = m ∧ sub.length = E19N21STS21.M.pop15 m := by
  intro L
  induction L with
  | nil =>
    intro _ _ m hm hsub
    refine ⟨[], List.Sublist.slnil, ?_, ?_⟩
    · have hm0 : m = 0 := by
        apply eq_of_bitSet_eq; intro e
        rw [bitSet_zero]
        by_cases he : e < 15
        · cases hb : E19N21STS21.M.bitSet m e
          · rfl
          · exact (List.not_mem_nil (hsub e he hb)).elim
        · exact bitSet_false_of_lt_two_pow (k := 15) hm (by omega)
      simp [hm0]
    · have hm0 : m = 0 := by
        apply eq_of_bitSet_eq; intro e
        rw [bitSet_zero]
        by_cases he : e < 15
        · cases hb : E19N21STS21.M.bitSet m e
          · rfl
          · exact (List.not_mem_nil (hsub e he hb)).elim
        · exact bitSet_false_of_lt_two_pow (k := 15) hm (by omega)
      simp [hm0, pop15_eq_card, bitSet_zero]
  | cons pw rest ih =>
    intro hnd hpow m hm hsub
    obtain ⟨hnotmem, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hpow_rest : ∀ x ∈ rest, ∃ e < 15, x = 2 ^ e := fun x hx => hpow x (List.mem_cons_of_mem pw hx)
    obtain ⟨e0, he0, rfl⟩ := hpow pw (List.mem_cons_self ..)
    by_cases hb0 : E19N21STS21.M.bitSet m e0 = true
    · have hle : 2 ^ e0 ≤ m := by
        have hsum := sum_pow2_eq_of_bitSet (m := m) (S := (Finset.range 15).filter fun e => E19N21STS21.M.bitSet m e = true) fun e => by
          by_cases he : e < 15
          · simp only [mem_filter, mem_range, he, true_and]; cases E19N21STS21.M.bitSet m e <;> simp
          · rw [bitSet_false_of_lt_two_pow (k := 15) hm (by omega)]; simp [he]
        have hmem : e0 ∈ (Finset.range 15).filter fun e => E19N21STS21.M.bitSet m e = true := mem_filter.mpr ⟨mem_range.mpr he0, hb0⟩
        rw [hsum]; exact single_le_sum (fun _ _ => Nat.zero_le _) hmem
      set m' := m - 2 ^ e0
      have hm'_eq : m' + 2 ^ e0 = m := Nat.sub_add_cancel hle
      have hm'_lt : m' < 32768 := lt_of_le_of_lt (Nat.sub_le m (2 ^ e0)) hm
      have hm'_bit : ∀ e, E19N21STS21.M.bitSet m' e = if e = e0 then false else E19N21STS21.M.bitSet m e := by
        have hb'_f : E19N21STS21.M.bitSet m' e0 = false := by
          by_contra h
          have ht : E19N21STS21.M.bitSet m' e0 = true := by cases hx : E19N21STS21.M.bitSet m' e0 <;> simp_all
          have hsum_m : m = ∑ e ∈ (Finset.range 15).filter (fun e => E19N21STS21.M.bitSet m e = true), 2 ^ e :=
            sum_pow2_eq_of_bitSet fun e => by
              by_cases he : e < 15
              · simp only [mem_filter, mem_range, he, true_and]; cases E19N21STS21.M.bitSet m e <;> simp
              · rw [bitSet_false_of_lt_two_pow (k := 15) hm (by omega)]; simp [he]
          have hsum_m' : m' = ∑ e ∈ (Finset.range 15).filter (fun e => E19N21STS21.M.bitSet m' e = true), 2 ^ e :=
            sum_pow2_eq_of_bitSet fun e => by
              by_cases he : e < 15
              · simp only [mem_filter, mem_range, he, true_and]; cases E19N21STS21.M.bitSet m' e <;> simp
              · rw [bitSet_false_of_lt_two_pow (k := 15) hm'_lt (by omega)]; simp [he]
          -- Bit e0 of m' + 2^e0 carries if bitSet m' e0 = true, so bitSet (m' + 2^e0) e0 = false!
          have hdiv : (m' + 2 ^ e0) / 2 ^ e0 = m' / 2 ^ e0 + 1 := Nat.add_div_right m' (Nat.two_pow_pos e0)
          have hb_m : E19N21STS21.M.bitSet m e0 = false := by
            rw [← hm'_eq]; unfold E19N21STS21.M.bitSet; rw [nat_div_eq, nat_mod_eq, nat_pow_eq, hdiv]
            unfold E19N21STS21.M.bitSet at ht; simp only [nat_div_eq, nat_mod_eq, nat_pow_eq, nat_beq_eq_decide, decide_eq_true_eq] at ht
            rw [nat_beq_eq_decide]; simp; omega
          rw [hb0] at hb_m; contradiction
        intro e
        have hadd := bitSet_add_two_pow hb'_f e
        rw [hm'_eq] at hadd
        by_cases he : e = e0
        · subst he; simp [hb'_f]
        · simp [he] at hadd ⊢; exact hadd.symm
      have hsub' : ∀ e < 15, E19N21STS21.M.bitSet m' e = true → 2 ^ e ∈ rest := by
        intro e he hbe
        rw [hm'_bit e] at hbe
        by_cases heq : e = e0
        · simp [heq] at hbe
        · simp only [heq, ite_false] at hbe
          rcases List.mem_cons.mp (hsub e he hbe) with hp | hr
          · exact (heq ((Nat.pow_right_injective (by omega : 2 ≤ 2)) hp)).elim
          · exact hr
      obtain ⟨sub', hsub_l, hsub_sum, hsub_len⟩ := ih hnd_rest hpow_rest m' hm'_lt hsub'
      refine ⟨2 ^ e0 :: sub', List.Sublist.cons_cons _ hsub_l, ?_, ?_⟩
      · simp only [List.sum_cons, hsub_sum]; omega
      · simp only [List.length_cons, hsub_len, pop15_eq_card]
        have hfilt : ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet m e = true) =
            insert e0 ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet m' e = true) := by
          ext e; simp only [mem_filter, mem_range, mem_insert, hm'_bit]
          by_cases he : e = e0
          · subst he; simp [he0, hb0]
          · simp [he]
        rw [hfilt, card_insert_of_notMem]
        simp [hm'_bit]
    · have hsub' : ∀ e < 15, E19N21STS21.M.bitSet m e = true → 2 ^ e ∈ rest := by
        intro e he hbe
        rcases List.mem_cons.mp (hsub e he hbe) with hp | hr
        · have heq : e = e0 := Nat.pow_right_injective (by omega : 2 ≤ 2) hp
          subst heq; exact (hb0 hbe).elim
        · exact hr
      obtain ⟨sub', hsub_l, hsub_sum, hsub_len⟩ := ih hnd_rest hpow_rest m hm hsub'
      exact ⟨sub', List.Sublist.cons _ hsub_l, hsub_sum, hsub_len⟩

private lemma FiveBlockCfg.sum_masks (cfg : FiveBlockCfg) :
    cfg.m 0 + cfg.m 1 + cfg.m 2 + cfg.m 3 + cfg.m 4 = 32767 ∧
    E19N21STS21.M.infSz (cfg.p 0) + E19N21STS21.M.infSz (cfg.p 1) + E19N21STS21.M.infSz (cfg.p 2) + E19N21STS21.M.infSz (cfg.p 3) + E19N21STS21.M.infSz (cfg.p 4) = 15 := by
  have hd : ∀ i j : Fin 5, i ≠ j → ∀ e, !(E19N21STS21.M.bitSet (cfg.m i) e && E19N21STS21.M.bitSet (cfg.m j) e) = true := fun i j hij =>
    (masksDisj15_iff_all (lt_32768_of_isValidMask (cfg.hB i).1)).mp (cfg.hdisj i j hij)
  have hd01 := hd 0 1 (by decide)
  have hd01_2 := disj_add_of_disj hd01 (hd 0 2 (by decide)) (hd 1 2 (by decide))
  have hd012_3 : ∀ e, !(E19N21STS21.M.bitSet (cfg.m 0 + cfg.m 1 + cfg.m 2) e && E19N21STS21.M.bitSet (cfg.m 3) e) = true :=
    disj_add_of_disj hd01_2 (disj_add_of_disj hd01 (hd 0 3 (by decide)) (hd 1 3 (by decide))) (hd 2 3 (by decide))
  have hd0123_4 : ∀ e, !(E19N21STS21.M.bitSet (cfg.m 0 + cfg.m 1 + cfg.m 2 + cfg.m 3) e && E19N21STS21.M.bitSet (cfg.m 4) e) = true :=
    disj_add_of_disj hd012_3
      (disj_add_of_disj hd01_2 (disj_add_of_disj hd01 (hd 0 4 (by decide)) (hd 1 4 (by decide))) (hd 2 4 (by decide)))
      (hd 3 4 (by decide))
  have hsum : cfg.m 0 + cfg.m 1 + cfg.m 2 + cfg.m 3 + cfg.m 4 = 32767 := by
    apply eq_of_bitSet_eq; intro e
    rw [bitSet_add_disj hd0123_4 e, bitSet_add_disj hd012_3 e, bitSet_add_disj hd01_2 e, bitSet_add_disj hd01 e]
    by_cases he : e < 15
    · have h32 : E19N21STS21.M.bitSet 32767 e = true := by interval_cases e <;> decide
      rw [h32]
      obtain ⟨i, hi⟩ := cfg.hpart e he
      fin_cases i
      · simp [show E19N21STS21.M.bitSet (cfg.m 0) e = true from hi]
      · simp [show E19N21STS21.M.bitSet (cfg.m 1) e = true from hi]
      · simp [show E19N21STS21.M.bitSet (cfg.m 2) e = true from hi]
      · simp [show E19N21STS21.M.bitSet (cfg.m 3) e = true from hi]
      · simp [show E19N21STS21.M.bitSet (cfg.m 4) e = true from hi]
    · have h32 : E19N21STS21.M.bitSet 32767 e = false := bitSet_false_of_lt_two_pow (k := 15) (by omega) (by omega)
      have h0 : E19N21STS21.M.bitSet (cfg.m 0) e = false := bitSet_false_of_lt_two_pow (k := 15) (lt_32768_of_isValidMask (cfg.hB 0).1) (by omega)
      have h1 : E19N21STS21.M.bitSet (cfg.m 1) e = false := bitSet_false_of_lt_two_pow (k := 15) (lt_32768_of_isValidMask (cfg.hB 1).1) (by omega)
      have h2 : E19N21STS21.M.bitSet (cfg.m 2) e = false := bitSet_false_of_lt_two_pow (k := 15) (lt_32768_of_isValidMask (cfg.hB 2).1) (by omega)
      have h3 : E19N21STS21.M.bitSet (cfg.m 3) e = false := bitSet_false_of_lt_two_pow (k := 15) (lt_32768_of_isValidMask (cfg.hB 3).1) (by omega)
      have h4 : E19N21STS21.M.bitSet (cfg.m 4) e = false := bitSet_false_of_lt_two_pow (k := 15) (lt_32768_of_isValidMask (cfg.hB 4).1) (by omega)
      simp [h32, h0, h1, h2, h3, h4]
  refine ⟨hsum, ?_⟩
  have hsz : ∀ i : Fin 5, E19N21STS21.M.infSz (cfg.p i) = ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (cfg.m i) e = true).card := fun i => by
    rw [← pop15_eq_card]; exact (validInfo_fields (cfg.hB i).1).2.2.2.2.2.1
  let F (i : Fin 5) : Finset ℕ := (Finset.range 15).filter fun e => E19N21STS21.M.bitSet (cfg.m i) e = true
  have hpw : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint F := by
    intro i _ j _ hij; show Disjoint (F i) (F j); rw [disjoint_left]; intro e h1 h2
    have := hd i j hij e; rw [(mem_filter.mp h1).2, (mem_filter.mp h2).2] at this; simp at this
  have hbiu : (univ : Finset (Fin 5)).biUnion F = Finset.range 15 := by
    ext e; simp only [F, mem_biUnion, mem_univ, true_and, mem_filter, mem_range]
    constructor
    · rintro ⟨_, he, _⟩; exact he
    · intro he; obtain ⟨i, hi⟩ := cfg.hpart e he; exact ⟨i, he, hi⟩
  have htot := card_biUnion hpw
  rw [hbiu, card_range] at htot
  have hsum5 : ∑ i : Fin 5, (F i).card = (F 0).card + (F 1).card + (F 2).card + (F 3).card + (F 4).card := by
    rw [Fin.sum_univ_five]
  rw [hsum5] at htot; dsimp only [F] at htot
  rw [hsz 0, hsz 1, hsz 2, hsz 3, hsz 4]; omega

private lemma ite_bool_false_imp {c : Bool} {b : Bool} (h : (if c = true then true else b) = true)
    (hc : c = false) : b = true := by rwa [hc] at h

private lemma ite_beq_true_imp {a b : ℕ} {x y : Bool} (h : (if Nat.beq a b = true then x else y) = true)
    (heq : a = b) : x = true := by rw [nat_beq_eq_decide, decide_eq_true heq] at h; exact h

private lemma ite_beq_false_imp {a b : ℕ} {x y : Bool} (h : (if Nat.beq a b = true then x else y) = true)
    (hne : a ≠ b) : y = true := by rw [nat_beq_eq_decide, decide_eq_false hne] at h; exact h

private lemma match_cons_imp {L : List ℕ} {pw : ℕ} {rest : List ℕ} {f : ℕ → List ℕ → Bool}
    (h : (match L with | [] => true | x :: xs => f x xs) = true) (hL : L = pw :: rest) : f pw rest = true := by
  rw [hL] at h; exact h

private lemma foldSubsets_sound' (f : ℕ → ℕ → Bool) (lo hi : ℕ) (L : List ℕ) (remLen sz cur : ℕ)
    (hrl : remLen = L.length) (h : E19N21STS21.M.foldSubsets f lo hi L remLen sz cur = true)
    (sub : List ℕ) (hsub : sub.Sublist L) (hlo : lo ≤ sz + sub.length) (hhi : sz + sub.length ≤ hi) :
    f (cur + sub.sum) (sz + sub.length) = true := by
  rw [hrl] at h; exact foldSubsets_sound f lo hi L sz cur h sub hsub hlo hhi

private lemma scanRem3_sound (cfg : FiveBlockCfg) {ri0 : ℕ} (hri0 : ri0 < 8)
    (hm0 : cfg.m 0 = E19N21STS21.M.repOf ri0) (_hm1_ne : cfg.m 1 ≠ 0)
    (hri_le : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → E19N21STS21.M.infRi (cfg.p 1) ≤ E19N21STS21.M.infRi (cfg.p j))
    (hhead2 : ∀ pw2 rest1, E19N21STS21.M.maskPowsGo 15 (32767 - cfg.m 0 - cfg.m 1) 1 [] = pw2 :: rest1 →
      ∃ e2 < 15, pw2 = 2 ^ e2 ∧ E19N21STS21.M.bitSet (cfg.m 2) e2 = true)
    (hhead3 : ∀ pw3 rest2, E19N21STS21.M.maskPowsGo 15 (32767 - cfg.m 0 - cfg.m 1 - cfg.m 2) 1 [] = pw3 :: rest2 →
      ∃ e3 < 15, pw3 = 2 ^ e3 ∧ E19N21STS21.M.bitSet (cfg.m 3) e3 = true)
    (hscan : E19N21STS21.M.scanRem3 (E19N21STS21.M.capFlatOf ri0) (cfg.m 0) (E19N21STS21.M.maxCapOf ri0) (cfg.p 0) (cfg.m 1) (cfg.p 1)
      (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1))) (32767 - cfg.m 0 - cfg.m 1) = true) : False := by
  obtain ⟨hsum_m, hsum_sz⟩ := cfg.sum_masks
  have hri0_eq : E19N21STS21.M.infRi (cfg.p 0) = ri0 := by
    unfold FiveBlockCfg.p; rw [hm0]; exact (edge_props_all.2.2.1 ri0 (by omega)).2.1
  have hcd0 : ∀ j : Fin 5, j ≠ 0 →
      E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m j)) =
      E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 0)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 0))) (cfg.p j) := fun j _ => by
    unfold FiveBlockCfg.p; rw [hm0, (edge_props_all.2.2.1 ri0 (by omega)).2.1]
    exact (getCDFast_rep_eq hri0 (cfg.hB j).1).symm
  have hcap_pair : ∀ i j : Fin 5, i ≠ j →
      let cd := E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p i)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p i))) (cfg.p j)
      cd % 16 ≤ E19N21STS21.M.maxCapOf (E19N21STS21.M.infRi (cfg.p i)) ∧ (cfg.T1Set i j).card ≤ cd % 16 := by
    intro i j hij
    obtain ⟨hmc, hcap, _⟩ := cap_and_disj_sound (cfg.hB i) (cfg.hB j) (cfg.hdisj i j hij)
    exact ⟨hmc, hcap (cfg.T1Set i j) (cfg.hT1_valid i j hij)⟩
  have hr0 := cfg.row_sum 0; have hr1 := cfg.row_sum 1; have hr2 := cfg.row_sum 2
  have hsum0 : (cfg.T1Set 0 1).card + (cfg.T1Set 0 2).card + (cfg.T1Set 0 3).card + (cfg.T1Set 0 4).card = 18 - 2 * E19N21STS21.M.infSz (cfg.p 0) := by
    have her : (univ : Finset (Fin 5)).erase 0 = {1, 2, 3, 4} := by decide
    rw [her, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)] at hr0; omega
  have hsum1 : (cfg.T1Set 0 1).card + (cfg.T1Set 1 2).card + (cfg.T1Set 1 3).card + (cfg.T1Set 1 4).card = 18 - 2 * E19N21STS21.M.infSz (cfg.p 1) := by
    have her : (univ : Finset (Fin 5)).erase 1 = {0, 2, 3, 4} := by decide
    rw [her, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide), cfg.T1Set_card_symm 1 0] at hr1; omega
  have hsum2 : (cfg.T1Set 0 2).card + (cfg.T1Set 1 2).card + (cfg.T1Set 2 3).card + (cfg.T1Set 2 4).card = 18 - 2 * E19N21STS21.M.infSz (cfg.p 2) := by
    have her : (univ : Finset (Fin 5)).erase 2 = {0, 1, 3, 4} := by decide
    rw [her, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide),
      cfg.T1Set_card_symm 2 0, cfg.T1Set_card_symm 2 1] at hr2; omega
  have hp01 := hcap_pair 0 1 (by decide); rw [← hcd0 1 (by decide), hri0_eq] at hp01
  have hp02 := hcap_pair 0 2 (by decide); rw [← hcd0 2 (by decide), hri0_eq] at hp02
  have hp03 := hcap_pair 0 3 (by decide); rw [← hcd0 3 (by decide), hri0_eq] at hp03
  have hp04 := hcap_pair 0 4 (by decide); rw [← hcd0 4 (by decide), hri0_eq] at hp04
  have hp12 := hcap_pair 1 2 (by decide); have hp13 := hcap_pair 1 3 (by decide); have hp14 := hcap_pair 1 4 (by decide)
  have hp23 := hcap_pair 2 3 (by decide); have hp24 := hcap_pair 2 4 (by decide)
  have hsz2_le : E19N21STS21.M.infSz (cfg.p 2) ≤ E19N21STS21.M.infSz (cfg.p 1) := infSz_anti_ri (cfg.hB 1).1 (cfg.hB 2).1 (hri_le 2 (by decide) (by decide))
  have hsz3_le : E19N21STS21.M.infSz (cfg.p 3) ≤ E19N21STS21.M.infSz (cfg.p 1) := infSz_anti_ri (cfg.hB 1).1 (cfg.hB 3).1 (hri_le 3 (by decide) (by decide))
  have hsz4_le : E19N21STS21.M.infSz (cfg.p 4) ≤ E19N21STS21.M.infSz (cfg.p 1) := infSz_anti_ri (cfg.hB 1).1 (cfg.hB 4).1 (hri_le 4 (by decide) (by decide))
  have h0id : E19N21STS21.M.maskToId 0 = 0 := edge_props_all.2.2.2.2.1
  have h0p : E19N21STS21.M.getInfoPacked 0 = E19N21STS21.M.pInfo0 := edge_props_all.2.2.2.2.2.1
  set rem := 32767 - cfg.m 0 - cfg.m 1
  have hrem_eq : rem = cfg.m 2 + cfg.m 3 + cfg.m 4 := by omega
  unfold E19N21STS21.M.scanRem3 at hscan
  replace hscan := ite_blt_imp hscan (by simp only [nat_sub_eq, nat_mul_eq, nat_add_eq, nat_mod_eq]; omega)
  replace hscan := ite_blt_imp hscan (by simp only [nat_sub_eq, nat_mul_eq, nat_add_eq, nat_mod_eq]; omega)
  by_cases hrem0 : rem = 0
  · replace hscan := ite_beq_true_imp hscan hrem0
    have hm2 : cfg.m 2 = 0 := by omega
    have hm3 : cfg.m 3 = 0 := by omega
    have hm4 : cfg.m 4 = 0 := by omega
    have hp2 : cfg.p 2 = E19N21STS21.M.pInfo0 := by unfold FiveBlockCfg.p; rw [hm2, h0id, h0p]
    have hp3 : cfg.p 3 = E19N21STS21.M.pInfo0 := by unfold FiveBlockCfg.p; rw [hm3, h0id, h0p]
    have hp4 : cfg.p 4 = E19N21STS21.M.pInfo0 := by unfold FiveBlockCfg.p; rw [hm4, h0id, h0p]
    have hchk : E19N21STS21.M.checkLeafFast (cfg.m 0) (cfg.m 1) (cfg.m 2) (cfg.m 3) (cfg.m 4)
        (cfg.p 0) (cfg.p 1) (cfg.p 2) (cfg.p 3) (cfg.p 4)
        (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1)))
        (E19N21STS21.M.infInvE (cfg.p 2)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 2)))
        (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1)))
        (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 2)))
        (E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) (cfg.p 2))
        (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 3)))
        (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 4))) = true := by
      rw [hm2, hm3, hm4, hp2, hp3, hp4, h0id]; exact hscan
    exact checkLeafFast_sound cfg hri0 hm0 hchk
  · replace hscan := ite_beq_false_imp hscan hrem0
    replace hscan := ite_blt_imp hscan (by simp only [nat_sub_eq, nat_mul_eq, nat_add_eq]; omega)
    obtain ⟨hnd1, hlen1⟩ := maskPowsGo_nodup_and_len 15 rem 1 [] (by omega) (fun _ h => by simp at h) List.nodup_nil
    simp only [List.length_nil, zero_add] at hlen1
    have hrem_pop : ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet rem e = true).card = 15 - (E19N21STS21.M.infSz (cfg.p 0) + E19N21STS21.M.infSz (cfg.p 1)) := by
      have hd_all : ∀ i j : Fin 5, i ≠ j → ∀ e, !(E19N21STS21.M.bitSet (cfg.m i) e && E19N21STS21.M.bitSet (cfg.m j) e) = true := fun i j hij =>
        (masksDisj15_iff_all (lt_32768_of_isValidMask (cfg.hB i).1)).mp (cfg.hdisj i j hij)
      have hd23 := hd_all 2 3 (by decide)
      have hd234 := disj_add_of_disj hd23 (hd_all 2 4 (by decide)) (hd_all 3 4 (by decide))
      have hbits : ∀ e < 15, E19N21STS21.M.bitSet rem e = true ↔ E19N21STS21.M.bitSet (cfg.m 2) e = true ∨ E19N21STS21.M.bitSet (cfg.m 3) e = true ∨ E19N21STS21.M.bitSet (cfg.m 4) e = true := fun e _ => by
        rw [hrem_eq, bitSet_add_disj hd234 e, bitSet_add_disj hd23 e]; simp [or_assoc]
      have hsz_i : ∀ i : Fin 5, E19N21STS21.M.infSz (cfg.p i) = ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (cfg.m i) e = true).card := fun i => by
        rw [← pop15_eq_card]; exact (validInfo_fields (cfg.hB i).1).2.2.2.2.2.1
      let F (i : Fin 5) := (Finset.range 15).filter fun e => E19N21STS21.M.bitSet (cfg.m i) e = true
      have heq_f : ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet rem e = true) = F 2 ∪ F 3 ∪ F 4 := by
        ext e; simp only [F, mem_filter, mem_range, mem_union]
        by_cases he : e < 15
        · simp only [he, true_and, hbits e he]; tauto
        · simp [he]
      have hd23_f : Disjoint (F 2) (F 3) := by
        rw [disjoint_left]; intro e h1 h2; have := hd23 e; rw [(mem_filter.mp h1).2, (mem_filter.mp h2).2] at this; simp at this
      have hd234_f : Disjoint (F 2 ∪ F 3) (F 4) := by
        rw [disjoint_left]; intro e h1 h2
        rcases mem_union.mp h1 with h | h
        · have := hd_all 2 4 (by decide) e; rw [(mem_filter.mp h).2, (mem_filter.mp h2).2] at this; simp at this
        · have := hd_all 3 4 (by decide) e; rw [(mem_filter.mp h).2, (mem_filter.mp h2).2] at this; simp at this
      rw [heq_f, card_union_of_disjoint hd234_f, card_union_of_disjoint hd23_f, ← hsz_i 2, ← hsz_i 3, ← hsz_i 4]
      omega
    have hrem_pos : 0 < (E19N21STS21.M.maskPowsGo 15 rem 1 []).length := by
      rw [hlen1, hrem_pop]
      by_contra h0
      have hsz234 : E19N21STS21.M.infSz (cfg.p 2) = 0 ∧ E19N21STS21.M.infSz (cfg.p 3) = 0 ∧ E19N21STS21.M.infSz (cfg.p 4) = 0 := by omega
      have hz : ∀ i : Fin 5, E19N21STS21.M.infSz (cfg.p i) = 0 → cfg.m i = 0 := fun i hi => by
        have hpop : E19N21STS21.M.pop15 (cfg.m i) = 0 := by rw [← (validInfo_fields (cfg.hB i).1).2.2.2.2.2.1]; exact hi
        rw [pop15_eq_card, card_eq_zero, filter_eq_empty_iff] at hpop
        apply eq_of_bitSet_eq; intro e; rw [bitSet_zero]
        by_cases he : e < 15
        · cases hb : E19N21STS21.M.bitSet (cfg.m i) e; rfl; exact (hpop (mem_range.mpr he) hb).elim
        · exact bitSet_false_of_lt_two_pow (k := 15) (lt_32768_of_isValidMask (cfg.hB i).1) (by omega)
      have := hz 2 hsz234.1; have := hz 3 hsz234.2.1; have := hz 4 hsz234.2.2; omega
    cases hmp1 : E19N21STS21.M.maskPowsGo 15 rem 1 [] with
    | nil => rw [hmp1] at hrem_pos; simp at hrem_pos
    | cons pw2 rest1 =>
      replace hscan := match_cons_imp hscan hmp1
      rw [hmp1] at hnd1 hlen1
      simp only [List.length_cons] at hlen1
      obtain ⟨e2, he2, rfl, hbe2⟩ := hhead2 pw2 rest1 hmp1
      have hpow_mp1 : ∀ x ∈ (2 ^ e2 :: rest1), ∃ e < 15, x = 2 ^ e := by
        intro x hx
        have hsp := (maskPowsGo_spec 15 rem 1 [] x).mp (hmp1 ▸ hx)
        simp only [List.not_mem_nil, false_or, one_mul] at hsp
        obtain ⟨j, hj, _, rfl⟩ := hsp; exact ⟨j, hj, rfl⟩
      have hsub_m2 : ∀ e < 15, E19N21STS21.M.bitSet (cfg.m 2) e = true → 2 ^ e ∈ (2 ^ e2 :: rest1) := by
        intro e he hbe
        rw [← hmp1, maskPowsGo_spec]
        right; refine ⟨e, he, ?_, by simp⟩
        have hd_all : ∀ i j : Fin 5, i ≠ j → ∀ x, !(E19N21STS21.M.bitSet (cfg.m i) x && E19N21STS21.M.bitSet (cfg.m j) x) = true := fun i j hij =>
          (masksDisj15_iff_all (lt_32768_of_isValidMask (cfg.hB i).1)).mp (cfg.hdisj i j hij)
        have hd23 := hd_all 2 3 (by decide)
        have hd234 := disj_add_of_disj hd23 (hd_all 2 4 (by decide)) (hd_all 3 4 (by decide))
        rw [hrem_eq, bitSet_add_disj hd234 e, bitSet_add_disj hd23 e, hbe]; simp
      obtain ⟨hnotmem1, hnd_rest1⟩ := List.nodup_cons.mp hnd1
      obtain ⟨sub2_full, hsub2_full, hsum2_full, hlen2_full⟩ :=
        exists_sublist_of_mask (2 ^ e2 :: rest1) hnd1 hpow_mp1 (cfg.m 2) (lt_32768_of_isValidMask (cfg.hB 2).1) hsub_m2
      have hsub2_cons : ∃ sub2 : List ℕ, sub2.Sublist rest1 ∧ 2 ^ e2 + sub2.sum = cfg.m 2 ∧ 1 + sub2.length = E19N21STS21.M.infSz (cfg.p 2) := by
        cases hsub2_full with
        | cons _ hskip =>
          exfalso
          have hbit_f : E19N21STS21.M.bitSet sub2_full.sum e2 = false := by
            have hnod : sub2_full.Nodup := hskip.nodup hnd_rest1
            have hnot_in : 2 ^ e2 ∉ sub2_full := fun hm => hnotmem1 (hskip.subset hm)
            have hsum_eq : sub2_full.sum = ∑ e ∈ (Finset.range 15).filter (fun e => 2 ^ e ∈ sub2_full), 2 ^ e := by
              have hnod_f : ∀ (A : List ℕ), A.Nodup → (∀ x ∈ A, ∃ e < 15, x = 2 ^ e) →
                  A.sum = ∑ e ∈ (Finset.range 15).filter (fun e => 2 ^ e ∈ A), 2 ^ e := by
                intro A; induction A with
                | nil => intro _ _; simp
                | cons a as iha =>
                  intro hna hpa
                  obtain ⟨hna0, hnas⟩ := List.nodup_cons.mp hna
                  obtain ⟨ea, hea, rfl⟩ := hpa a (List.mem_cons_self ..)
                  have hf : (Finset.range 15).filter (fun e => 2 ^ e ∈ 2 ^ ea :: as) =
                      insert ea ((Finset.range 15).filter fun e => 2 ^ e ∈ as) := by
                    ext e; simp only [mem_filter, mem_range, mem_insert, List.mem_cons]
                    constructor
                    · rintro ⟨he, hp | hr⟩
                      · exact Or.inl (Nat.pow_right_injective (by omega : 2 ≤ 2) hp)
                      · exact Or.inr ⟨he, hr⟩
                    · rintro (rfl | ⟨he, hr⟩)
                      · exact ⟨hea, Or.inl rfl⟩
                      · exact ⟨he, Or.inr hr⟩
                  rw [List.sum_cons, hf, sum_insert (by simp [hna0]), iha hnas (fun x hx => hpa x (List.mem_cons_of_mem _ hx))]
              exact hnod_f sub2_full hnod fun x hx => hpow_mp1 x (List.mem_cons_of_mem _ (hskip.subset hx))
            rw [hsum_eq, bitSet_sum_finset]; simp [hnot_in]
          rw [hsum2_full, hbe2] at hbit_f; exact Bool.noConfusion hbit_f
        | cons_cons _ hsub2 =>
          simp only [List.sum_cons, List.length_cons] at hsum2_full hlen2_full
          have hsz2 : E19N21STS21.M.infSz (cfg.p 2) = E19N21STS21.M.pop15 (cfg.m 2) := (validInfo_fields (cfg.hB 2).1).2.2.2.2.2.1
          exact ⟨_, hsub2, hsum2_full, by omega⟩
      obtain ⟨sub2, hsub2, hsum2_eq, hlen2_eq⟩ := hsub2_cons
      have hlen_r1 : Nat.sub (Nat.sub 15 (Nat.add (E19N21STS21.M.infSz (cfg.p 0)) (E19N21STS21.M.infSz (cfg.p 1)))) 1 = rest1.length := by
        simp only [nat_sub_eq, nat_add_eq]; omega
      have hlo2 : (if Nat.blt (Nat.mul 2 (E19N21STS21.M.infSz (cfg.p 1))) (Nat.sub 15 (Nat.add (E19N21STS21.M.infSz (cfg.p 0)) (E19N21STS21.M.infSz (cfg.p 1)))) = true then
          Nat.sub (Nat.sub 15 (Nat.add (E19N21STS21.M.infSz (cfg.p 0)) (E19N21STS21.M.infSz (cfg.p 1)))) (Nat.mul 2 (E19N21STS21.M.infSz (cfg.p 1))) else 1) ≤ 1 + sub2.length := by
        simp only [nat_blt_eq_decide, nat_sub_eq, nat_mul_eq, nat_add_eq, decide_eq_true_eq]
        split_ifs <;> omega
      have hhi2 : 1 + sub2.length ≤ E19N21STS21.M.infSz (cfg.p 1) := by omega
      have hstep2 := foldSubsets_sound' _ _ _ rest1 _ 1 (2 ^ e2) hlen_r1 hscan sub2 hsub2 hlo2 hhi2
      have hstep2' : (fun m2 s2 =>
            if !(E19N21STS21.M.isValidMask m2) then true else
            let id2 := E19N21STS21.M.maskToId m2; let p2 := E19N21STS21.M.getInfoPacked id2
            if Nat.blt (E19N21STS21.M.infRi p2) (E19N21STS21.M.infRi (cfg.p 1)) then true else
            let cd02 := E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) id2; let c02 := Nat.mod cd02 16
            if Nat.blt (Nat.add (Nat.add (Nat.mod (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1))) 16) c02) (Nat.mul 2 (E19N21STS21.M.maxCapOf ri0))) (Nat.sub 18 (Nat.mul 2 (E19N21STS21.M.infSz (cfg.p 0)))) then true else
            let cd12 := E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) p2; let c12 := Nat.mod cd12 16
            if Nat.blt (Nat.add (Nat.add (Nat.mod (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1))) 16) c12) (Nat.mul 2 (E19N21STS21.M.maxCapOf (E19N21STS21.M.infRi (cfg.p 1))))) (Nat.sub 18 (Nat.mul 2 (E19N21STS21.M.infSz (cfg.p 1)))) then true else
            let r2 := Nat.sub 18 (Nat.mul 2 s2); let mc2 := E19N21STS21.M.maxCapOf (E19N21STS21.M.infRi p2)
            if Nat.blt (Nat.add (Nat.add c02 c12) (Nat.mul 2 mc2)) r2 then true else
            let invE2 := E19N21STS21.M.infInvE p2; let cf2 := E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi p2)
            let rem2 := Nat.sub rem m2
            if Nat.beq rem2 0 then E19N21STS21.M.checkLeafFast (cfg.m 0) (cfg.m 1) m2 0 0 (cfg.p 0) (cfg.p 1) p2 E19N21STS21.M.pInfo0 E19N21STS21.M.pInfo0 (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) invE2 cf2 (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1))) cd02 cd12 (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) 0) (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) 0)
            else
              let rem2Sz := Nat.sub (Nat.sub 15 (Nat.add (E19N21STS21.M.infSz (cfg.p 0)) (E19N21STS21.M.infSz (cfg.p 1)))) s2
              if Nat.blt (Nat.mul 2 (E19N21STS21.M.infSz (cfg.p 1))) rem2Sz then true else
              match E19N21STS21.M.maskPowsGo 15 rem2 1 [] with
              | [] => true
              | pw3 :: rest2 =>
                let lo3 := if Nat.blt (E19N21STS21.M.infSz (cfg.p 1)) rem2Sz then Nat.sub rem2Sz (E19N21STS21.M.infSz (cfg.p 1)) else 1
                E19N21STS21.M.foldSubsets (fun m3 _ =>
                  if !(E19N21STS21.M.isValidMask m3) then true else
                  let id3 := E19N21STS21.M.maskToId m3; let p3 := E19N21STS21.M.getInfoPacked id3
                  if Nat.blt (E19N21STS21.M.infRi p3) (E19N21STS21.M.infRi (cfg.p 1)) then true else
                  let m4 := Nat.sub rem2 m3
                  if Nat.beq m4 0 then
                    let cd03 := E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) id3; let c03 := Nat.mod cd03 16
                    if Nat.blt (Nat.add (Nat.add (Nat.add (Nat.mod (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1))) 16) c02) c03) (E19N21STS21.M.maxCapOf ri0)) (Nat.sub 18 (Nat.mul 2 (E19N21STS21.M.infSz (cfg.p 0)))) then true else
                    E19N21STS21.M.checkLeafFast (cfg.m 0) (cfg.m 1) m2 m3 0 (cfg.p 0) (cfg.p 1) p2 p3 E19N21STS21.M.pInfo0 (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) invE2 cf2 (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1))) cd02 cd12 cd03 (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) 0)
                  else if !(E19N21STS21.M.isValidMask m4) then true
                  else
                    let id4 := E19N21STS21.M.maskToId m4; let p4 := E19N21STS21.M.getInfoPacked id4
                    if Nat.blt (E19N21STS21.M.infRi p4) (E19N21STS21.M.infRi (cfg.p 1)) then true else
                    let cd03 := E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) id3; let c03 := Nat.mod cd03 16
                    if Nat.blt (Nat.add (Nat.add (Nat.add (Nat.mod (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1))) 16) c02) c03) (E19N21STS21.M.maxCapOf ri0)) (Nat.sub 18 (Nat.mul 2 (E19N21STS21.M.infSz (cfg.p 0)))) then true else
                    E19N21STS21.M.checkLeafFast (cfg.m 0) (cfg.m 1) m2 m3 m4 (cfg.p 0) (cfg.p 1) p2 p3 p4 (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) invE2 cf2 (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1))) cd02 cd12 cd03 (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) id4)
                ) lo3 (E19N21STS21.M.infSz (cfg.p 1)) rest2 (Nat.sub rem2Sz 1) 1 pw3) (cfg.m 2) (E19N21STS21.M.infSz (cfg.p 2)) = true := by
        rw [← hsum2_eq, ← hlen2_eq]; exact hstep2
      dsimp only at hstep2'
      replace hstep2' := ite_bool_false_imp hstep2' (by rw [(cfg.hB 2).1]; rfl)
      replace hstep2' := ite_blt_imp hstep2' (hri_le 2 (by decide) (by decide))
      replace hstep2' := ite_blt_imp hstep2' (by simp only [nat_sub_eq, nat_mul_eq, nat_add_eq, nat_mod_eq]; omega)
      replace hstep2' := ite_blt_imp hstep2' (by
        simp only [nat_sub_eq, nat_mul_eq, nat_add_eq, nat_mod_eq]
        show 18 - 2 * E19N21STS21.M.infSz (cfg.p 1) ≤ E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1)) % 16 +
          E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) (cfg.p 2) % 16 + 2 * E19N21STS21.M.maxCapOf (E19N21STS21.M.infRi (cfg.p 1)); omega)
      replace hstep2' := ite_blt_imp hstep2' (by
        simp only [nat_sub_eq, nat_mul_eq, nat_add_eq, nat_mod_eq]
        show 18 - 2 * E19N21STS21.M.infSz (cfg.p 2) ≤ E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 2)) % 16 +
          E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) (cfg.p 2) % 16 + 2 * E19N21STS21.M.maxCapOf (E19N21STS21.M.infRi (cfg.p 2)); omega)
      set rem2 := Nat.sub rem (cfg.m 2)
      have hrem2_eq : rem2 = cfg.m 3 + cfg.m 4 := by dsimp only [rem2]; rw [nat_sub_eq]; omega
      by_cases hrem2_0 : rem2 = 0
      · replace hstep2' := ite_beq_true_imp hstep2' hrem2_0
        have hm3 : cfg.m 3 = 0 := by omega
        have hm4 : cfg.m 4 = 0 := by omega
        have hp3 : cfg.p 3 = E19N21STS21.M.pInfo0 := by unfold FiveBlockCfg.p; rw [hm3, h0id, h0p]
        have hp4 : cfg.p 4 = E19N21STS21.M.pInfo0 := by unfold FiveBlockCfg.p; rw [hm4, h0id, h0p]
        have hchk : E19N21STS21.M.checkLeafFast (cfg.m 0) (cfg.m 1) (cfg.m 2) (cfg.m 3) (cfg.m 4)
            (cfg.p 0) (cfg.p 1) (cfg.p 2) (cfg.p 3) (cfg.p 4)
            (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1)))
            (E19N21STS21.M.infInvE (cfg.p 2)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 2)))
            (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1)))
            (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 2)))
            (E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) (cfg.p 2))
            (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 3)))
            (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 4))) = true := by
          rw [hm3, hm4, hp3, hp4, h0id]; exact hstep2'
        exact checkLeafFast_sound cfg hri0 hm0 hchk
      · replace hstep2' := ite_beq_false_imp hstep2' hrem2_0
        replace hstep2' := ite_blt_imp hstep2' (by simp only [nat_sub_eq, nat_mul_eq, nat_add_eq]; omega)
        obtain ⟨hnd2, hlen2⟩ := maskPowsGo_nodup_and_len 15 rem2 1 [] (by omega) (fun _ h => by simp at h) List.nodup_nil
        simp only [List.length_nil, zero_add] at hlen2
        have hrem2_pop : ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet rem2 e = true).card =
            15 - (E19N21STS21.M.infSz (cfg.p 0) + E19N21STS21.M.infSz (cfg.p 1)) - E19N21STS21.M.infSz (cfg.p 2) := by
          have hd34 := (masksDisj15_iff_all (lt_32768_of_isValidMask (cfg.hB 3).1)).mp (cfg.hdisj 3 4 (by decide))
          have hbits : ∀ e < 15, E19N21STS21.M.bitSet rem2 e = true ↔ E19N21STS21.M.bitSet (cfg.m 3) e = true ∨ E19N21STS21.M.bitSet (cfg.m 4) e = true := fun e _ => by
            rw [hrem2_eq, bitSet_add_disj hd34 e]; simp
          have hsz_i : ∀ i : Fin 5, E19N21STS21.M.infSz (cfg.p i) = ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (cfg.m i) e = true).card := fun i => by
            rw [← pop15_eq_card]; exact (validInfo_fields (cfg.hB i).1).2.2.2.2.2.1
          let F3 := (Finset.range 15).filter fun e => E19N21STS21.M.bitSet (cfg.m 3) e = true
          let F4 := (Finset.range 15).filter fun e => E19N21STS21.M.bitSet (cfg.m 4) e = true
          have heq_f : ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet rem2 e = true) = F3 ∪ F4 := by
            ext e; simp only [F3, F4, mem_filter, mem_range, mem_union]
            by_cases he : e < 15
            · simp only [he, true_and, hbits e he]
            · simp [he]
          have hd34_f : Disjoint F3 F4 := by
            rw [disjoint_left]; intro e h1 h2; have := hd34 e; rw [(mem_filter.mp h1).2, (mem_filter.mp h2).2] at this; simp at this
          rw [heq_f, card_union_of_disjoint hd34_f, ← hsz_i 3, ← hsz_i 4]; omega
        have hrem2_pos : 0 < (E19N21STS21.M.maskPowsGo 15 rem2 1 []).length := by
          rw [hlen2, hrem2_pop]
          by_contra h0
          have hsz34 : E19N21STS21.M.infSz (cfg.p 3) = 0 ∧ E19N21STS21.M.infSz (cfg.p 4) = 0 := by omega
          have hz : ∀ i : Fin 5, E19N21STS21.M.infSz (cfg.p i) = 0 → cfg.m i = 0 := fun i hi => by
            have hpop : E19N21STS21.M.pop15 (cfg.m i) = 0 := by rw [← (validInfo_fields (cfg.hB i).1).2.2.2.2.2.1]; exact hi
            rw [pop15_eq_card, card_eq_zero, filter_eq_empty_iff] at hpop
            apply eq_of_bitSet_eq; intro e; rw [bitSet_zero]
            by_cases he : e < 15
            · cases hb : E19N21STS21.M.bitSet (cfg.m i) e; rfl; exact (hpop (mem_range.mpr he) hb).elim
            · exact bitSet_false_of_lt_two_pow (k := 15) (lt_32768_of_isValidMask (cfg.hB i).1) (by omega)
          have := hz 3 hsz34.1; have := hz 4 hsz34.2; omega
        cases hmp2 : E19N21STS21.M.maskPowsGo 15 rem2 1 [] with
        | nil => rw [hmp2] at hrem2_pos; simp at hrem2_pos
        | cons pw3 rest2 =>
          replace hstep2' := match_cons_imp hstep2' hmp2
          rw [hmp2] at hnd2 hlen2
          simp only [List.length_cons] at hlen2
          have hmp2' : E19N21STS21.M.maskPowsGo 15 (32767 - cfg.m 0 - cfg.m 1 - cfg.m 2) 1 [] = pw3 :: rest2 := by
            simpa only [rem2, rem, nat_sub_eq] using hmp2
          obtain ⟨e3, he3, rfl, hbe3⟩ := hhead3 pw3 rest2 hmp2'
          have hpow_mp2 : ∀ x ∈ (2 ^ e3 :: rest2), ∃ e < 15, x = 2 ^ e := by
            intro x hx
            have hsp := (maskPowsGo_spec 15 rem2 1 [] x).mp (hmp2 ▸ hx)
            simp only [List.not_mem_nil, false_or, one_mul] at hsp
            obtain ⟨j, hj, _, rfl⟩ := hsp; exact ⟨j, hj, rfl⟩
          have hsub_m3 : ∀ e < 15, E19N21STS21.M.bitSet (cfg.m 3) e = true → 2 ^ e ∈ (2 ^ e3 :: rest2) := by
            intro e he hbe
            rw [← hmp2, maskPowsGo_spec]
            right; refine ⟨e, he, ?_, by simp⟩
            have hd34 := (masksDisj15_iff_all (lt_32768_of_isValidMask (cfg.hB 3).1)).mp (cfg.hdisj 3 4 (by decide))
            rw [hrem2_eq, bitSet_add_disj hd34 e, hbe]; simp
          obtain ⟨hnotmem2, hnd_rest2⟩ := List.nodup_cons.mp hnd2
          obtain ⟨sub3_full, hsub3_full, hsum3_full, hlen3_full⟩ :=
            exists_sublist_of_mask (2 ^ e3 :: rest2) hnd2 hpow_mp2 (cfg.m 3) (lt_32768_of_isValidMask (cfg.hB 3).1) hsub_m3
          have hsub3_cons : ∃ sub3 : List ℕ, sub3.Sublist rest2 ∧ 2 ^ e3 + sub3.sum = cfg.m 3 ∧ 1 + sub3.length = E19N21STS21.M.infSz (cfg.p 3) := by
            cases hsub3_full with
            | cons _ hskip =>
              exfalso
              have hbit_f : E19N21STS21.M.bitSet sub3_full.sum e3 = false := by
                have hnod : sub3_full.Nodup := hskip.nodup hnd_rest2
                have hnot_in : 2 ^ e3 ∉ sub3_full := fun hm => hnotmem2 (hskip.subset hm)
                have hsum_eq : sub3_full.sum = ∑ e ∈ (Finset.range 15).filter (fun e => 2 ^ e ∈ sub3_full), 2 ^ e := by
                  have hnod_f : ∀ (A : List ℕ), A.Nodup → (∀ x ∈ A, ∃ e < 15, x = 2 ^ e) →
                      A.sum = ∑ e ∈ (Finset.range 15).filter (fun e => 2 ^ e ∈ A), 2 ^ e := by
                    intro A; induction A with
                    | nil => intro _ _; simp
                    | cons a as iha =>
                      intro hna hpa
                      obtain ⟨hna0, hnas⟩ := List.nodup_cons.mp hna
                      obtain ⟨ea, hea, rfl⟩ := hpa a (List.mem_cons_self ..)
                      have hf : (Finset.range 15).filter (fun e => 2 ^ e ∈ 2 ^ ea :: as) =
                          insert ea ((Finset.range 15).filter fun e => 2 ^ e ∈ as) := by
                        ext e; simp only [mem_filter, mem_range, mem_insert, List.mem_cons]
                        constructor
                        · rintro ⟨he, hp | hr⟩
                          · exact Or.inl (Nat.pow_right_injective (by omega : 2 ≤ 2) hp)
                          · exact Or.inr ⟨he, hr⟩
                        · rintro (rfl | ⟨he, hr⟩)
                          · exact ⟨hea, Or.inl rfl⟩
                          · exact ⟨he, Or.inr hr⟩
                      rw [List.sum_cons, hf, sum_insert (by simp [hna0]), iha hnas (fun x hx => hpa x (List.mem_cons_of_mem _ hx))]
                  exact hnod_f sub3_full hnod fun x hx => hpow_mp2 x (List.mem_cons_of_mem _ (hskip.subset hx))
                rw [hsum_eq, bitSet_sum_finset]; simp [hnot_in]
              rw [hsum3_full, hbe3] at hbit_f; exact Bool.noConfusion hbit_f
            | cons_cons _ hsub3 =>
              simp only [List.sum_cons, List.length_cons] at hsum3_full hlen3_full
              have hsz3 : E19N21STS21.M.infSz (cfg.p 3) = E19N21STS21.M.pop15 (cfg.m 3) := (validInfo_fields (cfg.hB 3).1).2.2.2.2.2.1
              exact ⟨_, hsub3, hsum3_full, by omega⟩
          obtain ⟨sub3, hsub3, hsum3_eq, hlen3_eq⟩ := hsub3_cons
          have hlen_r2 : Nat.sub (Nat.sub (Nat.sub 15 (Nat.add (E19N21STS21.M.infSz (cfg.p 0)) (E19N21STS21.M.infSz (cfg.p 1)))) (E19N21STS21.M.infSz (cfg.p 2))) 1 = rest2.length := by
            simp only [nat_sub_eq, nat_add_eq]; omega
          have hlo3 : (if Nat.blt (E19N21STS21.M.infSz (cfg.p 1)) (Nat.sub (Nat.sub 15 (Nat.add (E19N21STS21.M.infSz (cfg.p 0)) (E19N21STS21.M.infSz (cfg.p 1)))) (E19N21STS21.M.infSz (cfg.p 2))) = true then
              Nat.sub (Nat.sub (Nat.sub 15 (Nat.add (E19N21STS21.M.infSz (cfg.p 0)) (E19N21STS21.M.infSz (cfg.p 1)))) (E19N21STS21.M.infSz (cfg.p 2))) (E19N21STS21.M.infSz (cfg.p 1)) else 1) ≤ 1 + sub3.length := by
            simp only [nat_blt_eq_decide, nat_sub_eq, nat_add_eq, decide_eq_true_eq]
            split_ifs <;> omega
          have hhi3 : 1 + sub3.length ≤ E19N21STS21.M.infSz (cfg.p 1) := by omega
          have hstep3 := foldSubsets_sound' _ _ _ rest2 _ 1 (2 ^ e3) hlen_r2 hstep2' sub3 hsub3 hlo3 hhi3
          have hstep3' : (fun m3 =>
                  if !(E19N21STS21.M.isValidMask m3) then true else
                  let id3 := E19N21STS21.M.maskToId m3; let p3 := E19N21STS21.M.getInfoPacked id3
                  if Nat.blt (E19N21STS21.M.infRi p3) (E19N21STS21.M.infRi (cfg.p 1)) then true else
                  let m4 := Nat.sub rem2 m3
                  if Nat.beq m4 0 then
                    let cd03 := E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) id3; let c03 := Nat.mod cd03 16
                    if Nat.blt (Nat.add (Nat.add (Nat.add (Nat.mod (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1))) 16) (Nat.mod (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 2))) 16)) c03) (E19N21STS21.M.maxCapOf ri0)) (Nat.sub 18 (Nat.mul 2 (E19N21STS21.M.infSz (cfg.p 0)))) then true else
                    E19N21STS21.M.checkLeafFast (cfg.m 0) (cfg.m 1) (cfg.m 2) m3 0 (cfg.p 0) (cfg.p 1) (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (cfg.m 2))) p3 E19N21STS21.M.pInfo0 (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) (E19N21STS21.M.infInvE (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (cfg.m 2)))) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (cfg.m 2))))) (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1))) (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 2))) (E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (cfg.m 2)))) cd03 (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) 0)
                  else if !(E19N21STS21.M.isValidMask m4) then true
                  else
                    let id4 := E19N21STS21.M.maskToId m4; let p4 := E19N21STS21.M.getInfoPacked id4
                    if Nat.blt (E19N21STS21.M.infRi p4) (E19N21STS21.M.infRi (cfg.p 1)) then true else
                    let cd03 := E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) id3; let c03 := Nat.mod cd03 16
                    if Nat.blt (Nat.add (Nat.add (Nat.add (Nat.mod (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1))) 16) (Nat.mod (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 2))) 16)) c03) (E19N21STS21.M.maxCapOf ri0)) (Nat.sub 18 (Nat.mul 2 (E19N21STS21.M.infSz (cfg.p 0)))) then true else
                    E19N21STS21.M.checkLeafFast (cfg.m 0) (cfg.m 1) (cfg.m 2) m3 m4 (cfg.p 0) (cfg.p 1) (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (cfg.m 2))) p3 p4 (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) (E19N21STS21.M.infInvE (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (cfg.m 2)))) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (cfg.m 2))))) (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1))) (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 2))) (E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (cfg.m 2)))) cd03 (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) id4)) (cfg.m 3) = true := by
            rw [← hsum3_eq]; exact hstep3
          dsimp only at hstep3'
          have hm4_eq : Nat.sub rem2 (cfg.m 3) = cfg.m 4 := by rw [nat_sub_eq]; omega
          replace hstep3' := ite_bool_false_imp hstep3' (by rw [(cfg.hB 3).1]; rfl)
          replace hstep3' := ite_blt_imp hstep3' (hri_le 3 (by decide) (by decide))
          by_cases hm4_0 : cfg.m 4 = 0
          · replace hstep3' := ite_beq_true_imp hstep3' (hm4_eq.trans hm4_0)
            replace hstep3' := ite_blt_imp hstep3' (by simp only [nat_sub_eq, nat_mul_eq, nat_add_eq, nat_mod_eq]; omega)
            have hp4 : cfg.p 4 = E19N21STS21.M.pInfo0 := by unfold FiveBlockCfg.p; rw [hm4_0, h0id, h0p]
            have hchk : E19N21STS21.M.checkLeafFast (cfg.m 0) (cfg.m 1) (cfg.m 2) (cfg.m 3) (cfg.m 4)
                (cfg.p 0) (cfg.p 1) (cfg.p 2) (cfg.p 3) (cfg.p 4)
                (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1)))
                (E19N21STS21.M.infInvE (cfg.p 2)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 2)))
                (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1)))
                (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 2)))
                (E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) (cfg.p 2))
                (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 3)))
                (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 4))) = true := by
              rw [hm4_0, hp4, h0id]; exact hstep3'
            exact checkLeafFast_sound cfg hri0 hm0 hchk
          · replace hstep3' := ite_beq_false_imp hstep3' (fun h => hm4_0 (hm4_eq.symm.trans h))
            have hv4 : E19N21STS21.M.isValidMask (Nat.sub rem2 (cfg.m 3)) = true := by rw [hm4_eq]; exact (cfg.hB 4).1
            replace hstep3' := ite_bool_false_imp hstep3' (by rw [hv4]; rfl)
            replace hstep3' := ite_blt_imp hstep3' (by rw [hm4_eq]; exact hri_le 4 (by decide) (by decide))
            replace hstep3' := ite_blt_imp hstep3' (by simp only [nat_sub_eq, nat_mul_eq, nat_add_eq, nat_mod_eq]; omega)
            have hp4 : cfg.p 4 = E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (Nat.sub rem2 (cfg.m 3))) := by
              unfold FiveBlockCfg.p; rw [hm4_eq]
            have hchk : E19N21STS21.M.checkLeafFast (cfg.m 0) (cfg.m 1) (cfg.m 2) (cfg.m 3) (cfg.m 4)
                (cfg.p 0) (cfg.p 1) (cfg.p 2) (cfg.p 3) (cfg.p 4)
                (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1)))
                (E19N21STS21.M.infInvE (cfg.p 2)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 2)))
                (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 1)))
                (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 2)))
                (E19N21STS21.M.getCDFast (E19N21STS21.M.infInvE (cfg.p 1)) (E19N21STS21.M.capFlatOf (E19N21STS21.M.infRi (cfg.p 1))) (cfg.p 2))
                (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 3)))
                (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.maskToId (cfg.m 4))) = true := by
              rw [hp4, ← hm4_eq]; exact hstep3'
            exact checkLeafFast_sound cfg hri0 hm0 hchk

private lemma scanR0_at (ri0 : ℕ) (hri0 : ri0 < 8) (m1 id1 p1 : ℕ)
    (hmem : (m1, id1, p1) ∈ (match ri0 with
      | 0 => E19N21STS21.M.m1Reps0 | 1 => E19N21STS21.M.m1Reps1 | 2 => E19N21STS21.M.m1Reps2 | 3 => E19N21STS21.M.m1Reps3
      | 4 => E19N21STS21.M.m1Reps4 | 5 => E19N21STS21.M.m1Reps5 | 6 => E19N21STS21.M.m1Reps6 | _ => E19N21STS21.M.m1Reps7)) :
    E19N21STS21.M.scanRem3 (E19N21STS21.M.capFlatOf ri0) (E19N21STS21.M.repOf ri0) (E19N21STS21.M.maxCapOf ri0) (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (E19N21STS21.M.repOf ri0)))
      m1 p1 (E19N21STS21.M.cdByFlatId (E19N21STS21.M.capFlatOf ri0) id1) (32767 - E19N21STS21.M.repOf ri0 - m1) = true := by
  rw [rep_info_eq ri0 hri0]
  interval_cases ri0
  · exact List.all_eq_true.mp scanR0_0_ok (m1, id1, p1) hmem
  · exact List.all_eq_true.mp scanR0_1_ok (m1, id1, p1) hmem
  · exact List.all_eq_true.mp scanR0_2_ok (m1, id1, p1) hmem
  · exact List.all_eq_true.mp scanR0_3_ok (m1, id1, p1) hmem
  · exact List.all_eq_true.mp scanR0_4_ok (m1, id1, p1) hmem
  · exact List.all_eq_true.mp scanR0_5_ok (m1, id1, p1) hmem
  · exact List.all_eq_true.mp scanR0_6_ok (m1, id1, p1) hmem
  · exact List.all_eq_true.mp scanR0_7_ok (m1, id1, p1) hmem

private lemma FiveBlockCfg.absurd (cfg : FiveBlockCfg) : False := by
  -- Step 1: Pick b0 minimizing infRi (cfg.p b), prove ri0 < 8
  obtain ⟨b0, _, hb0_min⟩ := exists_min_image (univ : Finset (Fin 5)) (fun b => E19N21STS21.M.infRi (cfg.p b)) ⟨0, mem_univ _⟩
  set ri0 := E19N21STS21.M.infRi (cfg.p b0)
  have hri0_lt12 : ri0 < 12 := (validInfo_fields (cfg.hB b0).1).2.2.2.2.2.2.2.1
  have hri0_lt8 : ri0 < 8 := by
    by_contra hge
    have hall2 : ∀ b : Fin 5, E19N21STS21.M.infSz (cfg.p b) ≤ 2 := fun b => by
      dsimp only [FiveBlockCfg.p]
      rw [infSz_eq_rep_pop (cfg.hB b).1]
      exact rep_sz_le_2_of_ge_8 (validInfo_fields (cfg.hB b).1).2.2.2.2.2.2.2.1
        (le_trans (by omega : 8 ≤ ri0) (hb0_min b (mem_univ b)))
    have hsum := cfg.sum_masks.2
    have := hall2 0; have := hall2 1; have := hall2 2; have := hall2 3; have := hall2 4; omega
  -- Swap b0 to 0, then apply infInvVP to put block 0 at repOf ri0
  let cfg1 := cfg.permBlocks (Equiv.swap 0 b0)
  have hri1_0 : E19N21STS21.M.infRi (cfg1.p 0) = ri0 := by simp [cfg1, FiveBlockCfg.permBlocks, FiveBlockCfg.p, ri0]
  have hri1_min : ∀ b : Fin 5, ri0 ≤ E19N21STS21.M.infRi (cfg1.p b) := fun b => hb0_min (Equiv.swap 0 b0 b) (mem_univ _)
  obtain ⟨_, _, _, _, _, _, _, _, hvp0, _, hrep0, _⟩ := validInfo_fields (cfg1.hB 0).1
  let cfg2 := cfg1.permVerts (E19N21STS21.M.infInvVP (cfg1.p 0)) hvp0
  have hm2_0 : cfg2.m 0 = E19N21STS21.M.repOf ri0 := by
    change E19N21STS21.M.applyVPMask (E19N21STS21.M.infInvVP (cfg1.p 0)) (cfg1.p 0) = E19N21STS21.M.repOf ri0
    dsimp only [FiveBlockCfg.p] at hri1_0 ⊢
    rw [hrep0, hri1_0]
  have hri2_eq : ∀ b : Fin 5, E19N21STS21.M.infRi (cfg2.p b) = E19N21STS21.M.infRi (cfg1.p b) := fun b =>
    infRi_applyVPMask hvp0 (cfg1.hB b)
  -- Step 2: Pick b1 ∈ {1,2,3,4} minimizing infRi (cfg2.p b), swap to 1
  obtain ⟨b1, hb1_mem, hb1_min⟩ := exists_min_image ({1, 2, 3, 4} : Finset (Fin 5)) (fun b => E19N21STS21.M.infRi (cfg2.p b)) ⟨1, by decide⟩
  have hb1_ne0 : b1 ≠ 0 := by fin_cases b1 <;> simp_all
  let cfg3 := cfg2.permBlocks (Equiv.swap 1 b1)
  have hm3_0 : cfg3.m 0 = E19N21STS21.M.repOf ri0 := by
    change cfg2.m (Equiv.swap 1 b1 0) = E19N21STS21.M.repOf ri0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hb1_ne0.symm, hm2_0]
  have hri3_ge0 : ri0 ≤ E19N21STS21.M.infRi (cfg3.p 1) := by
    change ri0 ≤ E19N21STS21.M.infRi (cfg2.p (Equiv.swap 1 b1 1))
    rw [Equiv.swap_apply_left, hri2_eq b1]; exact hri1_min b1
  have hri3_min : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → E19N21STS21.M.infRi (cfg3.p 1) ≤ E19N21STS21.M.infRi (cfg3.p j) := by
    intro j hj0 hj1
    change E19N21STS21.M.infRi (cfg2.p (Equiv.swap 1 b1 1)) ≤ E19N21STS21.M.infRi (cfg2.p (Equiv.swap 1 b1 j))
    rw [Equiv.swap_apply_left]
    apply hb1_min
    have hsw_ne0 : Equiv.swap 1 b1 j ≠ 0 := by
      intro h; have := (Equiv.swap 1 b1).injective (h.trans (Equiv.swap_apply_of_ne_of_ne (by decide) hb1_ne0.symm).symm)
      exact hj0 this
    generalize hx : Equiv.swap 1 b1 j = x at hsw_ne0 ⊢; fin_cases x <;> simp_all
  have hm3_1_ne0 : cfg3.m 1 ≠ 0 := by
    intro h0
    have hri11 : E19N21STS21.M.infRi (cfg3.p 1) = 11 := by
      unfold FiveBlockCfg.p; rw [h0, edge_props_all.2.2.2.2.1, edge_props_all.2.2.2.2.2.1]
      exact edge_props_all.2.2.2.2.2.2.2.1
    have hsz0_le6 : E19N21STS21.M.infSz (cfg3.p 0) ≤ 6 := by
      unfold FiveBlockCfg.p
      rw [infSz_eq_rep_pop (cfg3.hB 0).1]
      have : E19N21STS21.M.infRi (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (cfg3.m 0))) = ri0 := by rw [hm3_0]; exact (edge_props_all.2.2.1 ri0 (by omega)).2.1
      rw [this]; interval_cases ri0 <;> decide
    have hsz_zero : ∀ j : Fin 5, j ≠ 0 → E19N21STS21.M.infSz (cfg3.p j) = 0 := by
      intro j hj0
      have hge11 : 11 ≤ E19N21STS21.M.infRi (cfg3.p j) := by
        by_cases hj1 : j = 1
        · subst hj1; omega
        · have := hri3_min j hj0 hj1; omega
      have hlt12 : E19N21STS21.M.infRi (cfg3.p j) < 12 := (validInfo_fields (cfg3.hB j).1).2.2.2.2.2.2.2.1
      have hri_j : E19N21STS21.M.infRi (cfg3.p j) = 11 := by omega
      unfold FiveBlockCfg.p at hri_j ⊢
      rw [infSz_eq_rep_pop (cfg3.hB j).1, hri_j]; decide
    have hsum := cfg3.sum_masks.2
    have := hsz_zero 1 (by decide); have := hsz_zero 2 (by decide); have := hsz_zero 3 (by decide); have := hsz_zero 4 (by decide)
    omega
  -- Step 3: Apply m1Wit_of_disj to map cfg3.m 1 into m1Reps{ri0} while fixing repOf ri0
  obtain ⟨vp1, hvp1, hr0_fix, hm1_in⟩ := m1Wit_of_disj hri0_lt8 (cfg3.hB 1).1 hm3_1_ne0 (hm3_0 ▸ cfg3.hdisj 0 1 (by decide)) hri3_ge0
  let cfg4 := cfg3.permVerts vp1 hvp1
  have hm4_0 : cfg4.m 0 = E19N21STS21.M.repOf ri0 := by
    change E19N21STS21.M.applyVPMask vp1 (cfg3.p 0) = E19N21STS21.M.repOf ri0
    unfold FiveBlockCfg.p; rw [hm3_0]; exact hr0_fix
  have hri4_eq : ∀ b : Fin 5, E19N21STS21.M.infRi (cfg4.p b) = E19N21STS21.M.infRi (cfg3.p b) := fun b => infRi_applyVPMask hvp1 (cfg3.hB b)
  have hm4_1_ne0 : cfg4.m 1 ≠ 0 := by
    intro h0
    have hpop := pop15_applyVPMask hvp1 (cfg3.hB 1).1
    change E19N21STS21.M.pop15 (cfg4.m 1) = E19N21STS21.M.pop15 (cfg3.m 1) at hpop
    rw [h0, pop15_eq_card, pop15_eq_card] at hpop
    have hempty : ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (cfg3.m 1) e = true) = ∅ := by
      rw [← card_eq_zero, ← hpop]; simp [bitSet_zero]
    apply hm3_1_ne0; apply eq_of_bitSet_eq; intro e; rw [bitSet_zero]
    by_cases he : e < 15
    · cases hb : E19N21STS21.M.bitSet (cfg3.m 1) e; rfl
      have : e ∈ ((Finset.range 15).filter fun e => E19N21STS21.M.bitSet (cfg3.m 1) e = true) := mem_filter.mpr ⟨mem_range.mpr he, hb⟩
      rw [hempty] at this; simp at this
    · exact bitSet_false_of_lt_two_pow (k := 15) (lt_32768_of_isValidMask (cfg3.hB 1).1) (by omega)
  -- Step 4: Permute {2, 3, 4} so block 2 gets the head bit of rem and block 3 gets the head bit of rem2
  have hfix01 : ∀ (τ : Equiv.Perm (Fin 5)), τ 0 = 0 → τ 1 = 1 →
      (cfg4.permBlocks τ).m 0 = E19N21STS21.M.repOf ri0 ∧ (cfg4.permBlocks τ).m 1 = cfg4.m 1 ∧
      ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → E19N21STS21.M.infRi ((cfg4.permBlocks τ).p 1) ≤ E19N21STS21.M.infRi ((cfg4.permBlocks τ).p j) := by
    intro τ h0 h1
    refine ⟨by simp [FiveBlockCfg.permBlocks, h0, hm4_0], by simp [FiveBlockCfg.permBlocks, h1], fun j hj0 hj1 => ?_⟩
    change E19N21STS21.M.infRi (cfg4.p (τ 1)) ≤ E19N21STS21.M.infRi (cfg4.p (τ j))
    rw [h1, hri4_eq 1, hri4_eq (τ j)]
    exact hri3_min (τ j) (fun h => hj0 (τ.injective (h.trans h0.symm))) (fun h => hj1 (τ.injective (h.trans h1.symm)))
  -- First pick τ1 fixing {0, 1} so block 2 hits pw2 (if maskPowsGo 15 rem 1 [] is nonempty)
  have hstep_t1 : ∃ τ1 : Equiv.Perm (Fin 5), τ1 0 = 0 ∧ τ1 1 = 1 ∧
      ∀ pw2 rest1, E19N21STS21.M.maskPowsGo 15 (32767 - cfg4.m 0 - cfg4.m 1) 1 [] = pw2 :: rest1 →
        ∃ e2 < 15, pw2 = 2 ^ e2 ∧ E19N21STS21.M.bitSet ((cfg4.permBlocks τ1).m 2) e2 = true := by
    cases hmp1 : E19N21STS21.M.maskPowsGo 15 (32767 - cfg4.m 0 - cfg4.m 1) 1 [] with
    | nil => exact ⟨Equiv.refl _, rfl, rfl, fun _ _ h => by simp at h⟩
    | cons pw2 rest1 =>
      have hsp := (maskPowsGo_spec 15 (32767 - cfg4.m 0 - cfg4.m 1) 1 [] pw2).mp (hmp1 ▸ List.mem_cons_self ..)
      simp only [List.not_mem_nil, false_or, one_mul] at hsp
      obtain ⟨e2, he2, hbe2, rfl⟩ := hsp
      have hrem_eq : 32767 - cfg4.m 0 - cfg4.m 1 = cfg4.m 2 + cfg4.m 3 + cfg4.m 4 := by have := cfg4.sum_masks.1; omega
      have hd_all : ∀ i j : Fin 5, i ≠ j → ∀ e, !(E19N21STS21.M.bitSet (cfg4.m i) e && E19N21STS21.M.bitSet (cfg4.m j) e) = true := fun i j hij =>
        (masksDisj15_iff_all (lt_32768_of_isValidMask (cfg4.hB i).1)).mp (cfg4.hdisj i j hij)
      have hd23 := hd_all 2 3 (by decide)
      have hd234 := disj_add_of_disj hd23 (hd_all 2 4 (by decide)) (hd_all 3 4 (by decide))
      rw [hrem_eq, bitSet_add_disj hd234 e2, bitSet_add_disj hd23 e2] at hbe2
      simp only [Bool.or_eq_true] at hbe2
      rcases hbe2 with (h2 | h3) | h4
      · exact ⟨Equiv.refl _, rfl, rfl, fun _ _ h => by cases h; exact ⟨e2, he2, rfl, h2⟩⟩
      · exact ⟨Equiv.swap 2 3, by decide, by decide, fun _ _ h => by cases h; exact ⟨e2, he2, rfl, h3⟩⟩
      · exact ⟨Equiv.swap 2 4, by decide, by decide, fun _ _ h => by cases h; exact ⟨e2, he2, rfl, h4⟩⟩
  obtain ⟨τ1, hτ1_0, hτ1_1, hτ1_hit⟩ := hstep_t1
  let cfg5 := cfg4.permBlocks τ1
  -- Next pick τ2 fixing {0, 1, 2} so block 3 hits pw3
  have hstep_t2 : ∃ τ2 : Equiv.Perm (Fin 5), τ2 0 = 0 ∧ τ2 1 = 1 ∧ τ2 2 = 2 ∧
      ∀ pw3 rest2, E19N21STS21.M.maskPowsGo 15 (32767 - cfg5.m 0 - cfg5.m 1 - cfg5.m 2) 1 [] = pw3 :: rest2 →
        ∃ e3 < 15, pw3 = 2 ^ e3 ∧ E19N21STS21.M.bitSet ((cfg5.permBlocks τ2).m 3) e3 = true := by
    cases hmp2 : E19N21STS21.M.maskPowsGo 15 (32767 - cfg5.m 0 - cfg5.m 1 - cfg5.m 2) 1 [] with
    | nil => exact ⟨Equiv.refl _, rfl, rfl, rfl, fun _ _ h => by simp at h⟩
    | cons pw3 rest2 =>
      have hsp := (maskPowsGo_spec 15 (32767 - cfg5.m 0 - cfg5.m 1 - cfg5.m 2) 1 [] pw3).mp (hmp2 ▸ List.mem_cons_self ..)
      simp only [List.not_mem_nil, false_or, one_mul] at hsp
      obtain ⟨e3, he3, hbe3, rfl⟩ := hsp
      have hrem2_eq : 32767 - cfg5.m 0 - cfg5.m 1 - cfg5.m 2 = cfg5.m 3 + cfg5.m 4 := by have := cfg5.sum_masks.1; omega
      have hd34 := (masksDisj15_iff_all (lt_32768_of_isValidMask (cfg5.hB 3).1)).mp (cfg5.hdisj 3 4 (by decide))
      rw [hrem2_eq, bitSet_add_disj hd34 e3, Bool.or_eq_true] at hbe3
      rcases hbe3 with h3 | h4
      · exact ⟨Equiv.refl _, rfl, rfl, rfl, fun _ _ h => by cases h; exact ⟨e3, he3, rfl, h3⟩⟩
      · exact ⟨Equiv.swap 3 4, by decide, by decide, by decide, fun _ _ h => by cases h; exact ⟨e3, he3, rfl, h4⟩⟩
  obtain ⟨τ2, hτ2_0, hτ2_1, hτ2_2, hτ2_hit⟩ := hstep_t2
  let cfg6 := cfg5.permBlocks τ2
  have hcfg6_0 : cfg6.m 0 = E19N21STS21.M.repOf ri0 := by simp [cfg6, cfg5, FiveBlockCfg.permBlocks, hτ2_0, hτ1_0, hm4_0]
  have hcfg6_1 : cfg6.m 1 = cfg4.m 1 := by simp [cfg6, cfg5, FiveBlockCfg.permBlocks, hτ2_1, hτ1_1]
  have hcfg6_2 : cfg6.m 2 = cfg5.m 2 := by simp [cfg6, FiveBlockCfg.permBlocks, hτ2_2]
  have hcfg6_ri : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → E19N21STS21.M.infRi (cfg6.p 1) ≤ E19N21STS21.M.infRi (cfg6.p j) := by
    have hcomp := (hfix01 (τ2.trans τ1) (by simp [hτ2_0, hτ1_0]) (by simp [hτ2_1, hτ1_1])).2.2
    intro j hj0 hj1; exact hcomp j hj0 hj1
  have hscan := scanR0_at ri0 hri0_lt8 (cfg4.m 1) (E19N21STS21.M.maskToId (cfg4.m 1)) (cfg4.p 1) hm1_in
  rw [← hcfg6_0, ← hcfg6_1] at hscan
  have hcfg6_p1 : cfg6.p 1 = cfg4.p 1 := by unfold FiveBlockCfg.p; rw [hcfg6_1]
  rw [← hcfg6_p1] at hscan
  exact scanRem3_sound cfg6 hri0_lt8 hcfg6_0 (hcfg6_1 ▸ hm4_1_ne0) hcfg6_ri
    (fun pw2 rest1 hmp => by
      have hmp' : E19N21STS21.M.maskPowsGo 15 (32767 - cfg4.m 0 - cfg4.m 1) 1 [] = pw2 :: rest1 := by
        simpa [hcfg6_0, hm4_0, hcfg6_1] using hmp
      rw [hcfg6_2]; exact hτ1_hit pw2 rest1 hmp')
    (fun pw3 rest2 hmp => by
      have hmp' : E19N21STS21.M.maskPowsGo 15 (32767 - cfg5.m 0 - cfg5.m 1 - cfg5.m 2) 1 [] = pw3 :: rest2 := by
        simpa [cfg5, FiveBlockCfg.permBlocks, hτ1_0, hτ1_1, hcfg6_0, hm4_0, hcfg6_1, hcfg6_2] using hmp
      exact hτ2_hit pw3 rest2 hmp')
    hscan

-- Section 3C: From STS(21) with ν(K) < 6 to FiveBlockCfg, proving exists_m6_sts21!
theorem exists_m6_sts21 {K : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h70 : K.card = 70)
    (hM5 : ∃ M : Finset (Finset (Fin 21)), M ⊆ K ∧ M.card = 5 ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) :
    ∃ M : Finset (Finset (Fin 21)), M ⊆ K ∧ M.card = 6 ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := by
  by_contra hno6
  obtain ⟨M, hMsub, hMc, hMdisj⟩ := hM5
  -- Step 1: STS(21) pair uniqueness (deg(v) = 10 for all v, unique triple per pair x ≠ y)
  have hdeg_le : ∀ v : Fin 21, (K.filter fun A => v ∈ A).card ≤ 10 := by
    intro v
    let Kv := K.filter fun A => v ∈ A
    have hpw : (Kv : Set (Finset (Fin 21))).PairwiseDisjoint (fun A => A.erase v) := by
      intro A hA B hB hne; show Disjoint (A.erase v) (B.erase v); rw [disjoint_left]
      intro w hwA hwB
      have hvA := (mem_filter.mp hA).2; have hvB := (mem_filter.mp hB).2
      have hsub : ({v, w} : Finset (Fin 21)) ⊆ A ∩ B := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.mpr ⟨hvA, hvB⟩
        · exact mem_inter.mpr ⟨mem_of_mem_erase hwA, mem_of_mem_erase hwB⟩
      have h2 := card_le_card hsub
      rw [card_pair (ne_of_mem_erase hwA).symm] at h2
      have h1 := linear A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne; omega
    have hbiu_sub : Kv.biUnion (fun A => A.erase v) ⊆ (univ : Finset (Fin 21)).erase v := by
      intro w hw; obtain ⟨A, _, hwA⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨ne_of_mem_erase hwA, mem_univ w⟩
    have hcard_u : (Kv.biUnion fun A => A.erase v).card = 2 * Kv.card := by
      rw [card_biUnion hpw]
      have h2 : ∀ A ∈ Kv, (A.erase v).card = 2 := fun A hA => by
        rw [card_erase_of_mem (mem_filter.mp hA).2, unif A (mem_filter.mp hA).1]
      rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
    have hle := card_le_card hbiu_sub
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, hcard_u] at hle
    dsimp only [Kv] at hle; omega
  have hsum_deg : ∑ v : Fin 21, (K.filter fun A => v ∈ A).card = 210 := by
    have hdc : ∑ v : Fin 21, (K.filter fun A => v ∈ A).card = ∑ A ∈ K, A.card := by
      simp only [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun A _ => by simp
    rw [hdc, sum_congr rfl fun A hA => unif A hA, sum_const, smul_eq_mul, h70]
  have hdeg_eq : ∀ v : Fin 21, (K.filter fun A => v ∈ A).card = 10 := by
    intro v; by_contra hne
    have hlt : (K.filter fun A => v ∈ A).card ≤ 9 := by have := hdeg_le v; omega
    have hle209 : ∑ x : Fin 21, (K.filter fun A => x ∈ A).card ≤ 209 := by
      have hsp := Finset.add_sum_erase (univ : Finset (Fin 21)) (fun x => (K.filter fun A => x ∈ A).card) (mem_univ v)
      have her : ∑ x ∈ (univ : Finset (Fin 21)).erase v, (K.filter fun A => x ∈ A).card ≤ 200 := by
        calc _ ≤ ∑ _x ∈ (univ : Finset (Fin 21)).erase v, 10 := sum_le_sum fun x _ => hdeg_le x
          _ = 200 := by rw [sum_const, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    omega
  have hex_pair : ∀ x y : Fin 21, x ≠ y → ∃! T : Finset (Fin 21), T ∈ K ∧ x ∈ T ∧ y ∈ T := by
    intro x y hxy
    let Kx := K.filter fun A => x ∈ A
    have hpw : (Kx : Set (Finset (Fin 21))).PairwiseDisjoint (fun A => A.erase x) := by
      intro A hA B hB hne; show Disjoint (A.erase x) (B.erase x); rw [disjoint_left]
      intro w hwA hwB
      have hsub : ({x, w} : Finset (Fin 21)) ⊆ A ∩ B := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩
        · exact mem_inter.mpr ⟨mem_of_mem_erase hwA, mem_of_mem_erase hwB⟩
      have h2 := card_le_card hsub; rw [card_pair (ne_of_mem_erase hwA).symm] at h2
      have h1 := linear A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne; omega
    have hbiu_sub : Kx.biUnion (fun A => A.erase x) ⊆ (univ : Finset (Fin 21)).erase x := by
      intro w hw; obtain ⟨A, _, hwA⟩ := mem_biUnion.mp hw; exact mem_erase.mpr ⟨ne_of_mem_erase hwA, mem_univ w⟩
    have hcard_u : (Kx.biUnion fun A => A.erase x).card = 20 := by
      rw [card_biUnion hpw]
      have h2 : ∀ A ∈ Kx, (A.erase x).card = 2 := fun A hA => by
        rw [card_erase_of_mem (mem_filter.mp hA).2, unif A (mem_filter.mp hA).1]
      rw [sum_congr rfl h2, sum_const, smul_eq_mul, hdeg_eq x]
    have heq_u : Kx.biUnion (fun A => A.erase x) = (univ : Finset (Fin 21)).erase x :=
      eq_of_subset_of_card_le hbiu_sub (by rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, hcard_u])
    have hy_in : y ∈ Kx.biUnion (fun A => A.erase x) := by rw [heq_u]; exact mem_erase.mpr ⟨hxy.symm, mem_univ y⟩
    obtain ⟨T, hTKx, hyT⟩ := mem_biUnion.mp hy_in
    refine ⟨T, ⟨(mem_filter.mp hTKx).1, (mem_filter.mp hTKx).2, mem_of_mem_erase hyT⟩, fun T' ⟨hT'K, hxT', hyT'⟩ => ?_⟩
    by_contra hne
    have hsub : ({x, y} : Finset (Fin 21)) ⊆ T' ∩ T := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hxT', (mem_filter.mp hTKx).2⟩
      · exact mem_inter.mpr ⟨hyT', mem_of_mem_erase hyT⟩
    have h2 := card_le_card hsub; rw [card_pair hxy] at h2
    have h1 := linear T' hT'K T (mem_filter.mp hTKx).1 hne; omega
  let pairTriple (x y : Fin 21) (h : x ≠ y) : Finset (Fin 21) := Classical.choose (hex_pair x y h)
  have hpt_spec : ∀ x y (h : x ≠ y), pairTriple x y h ∈ K ∧ x ∈ pairTriple x y h ∧ y ∈ pairTriple x y h :=
    fun x y h => (Classical.choose_spec (hex_pair x y h)).1
  have hpt_uniq : ∀ x y (h : x ≠ y) T, T ∈ K → x ∈ T → y ∈ T → T = pairTriple x y h :=
    fun x y h T hTK hx hy => (Classical.choose_spec (hex_pair x y h)).2 T ⟨hTK, hx, hy⟩
  -- Helper: 6-matching contradiction from replacing r blocks of M with r+1 pairwise-disjoint triples
  have no_swap_1_to_2 : ∀ B ∈ M, ∀ T1 ∈ K, ∀ T2 ∈ K, T1 ≠ T2 → Disjoint T1 T2 →
      (∀ A ∈ M, A ≠ B → Disjoint T1 A) → (∀ A ∈ M, A ≠ B → Disjoint T2 A) → False := by
    intro B hBM T1 hT1K T2 hT2K h12 hd12 hT1M hT2M
    have hT1_not : T1 ∉ M.erase B := fun h => by
      have hd := hT1M T1 (mem_of_mem_erase h) (ne_of_mem_erase h)
      have hne : T1.Nonempty := card_pos.mp (by rw [unif T1 hT1K]; omega)
      obtain ⟨v, hv⟩ := hne; exact disjoint_left.mp hd hv hv
    have hT2_not : T2 ∉ M.erase B := fun h => by
      have hd := hT2M T2 (mem_of_mem_erase h) (ne_of_mem_erase h)
      have hne : T2.Nonempty := card_pos.mp (by rw [unif T2 hT2K]; omega)
      obtain ⟨v, hv⟩ := hne; exact disjoint_left.mp hd hv hv
    apply hno6
    refine ⟨insert T1 (insert T2 (M.erase B)), ?_, ?_, ?_⟩
    · intro X hX; simp only [mem_insert, mem_erase] at hX
      rcases hX with rfl | rfl | ⟨_, hXM⟩; exact hT1K; exact hT2K; exact hMsub hXM
    · rw [card_insert_of_notMem (by simp [h12, hT1_not]), card_insert_of_notMem hT2_not, card_erase_of_mem hBM, hMc]
    · intro X hX Y hY hXY
      simp only [mem_insert, mem_erase] at hX hY
      rcases hX with rfl | rfl | ⟨hXB, hXM⟩ <;> rcases hY with rfl | rfl | ⟨hYB, hYM⟩
      · exact (hXY rfl).elim
      · exact hd12
      · exact hT1M Y hYM hYB
      · exact hd12.symm
      · exact (hXY rfl).elim
      · exact hT2M Y hYM hYB
      · exact (hT1M X hXM hXB).symm
      · exact (hT2M X hXM hXB).symm
      · exact hMdisj X hXM Y hYM hXY
  have no_swap_2_to_3 : ∀ B1 ∈ M, ∀ B2 ∈ M, B1 ≠ B2 → ∀ T1 ∈ K, ∀ T2 ∈ K, ∀ T3 ∈ K,
      Disjoint T1 T2 → Disjoint T1 T3 → Disjoint T2 T3 →
      (∀ A ∈ M, A ≠ B1 → A ≠ B2 → Disjoint T1 A) →
      (∀ A ∈ M, A ≠ B1 → A ≠ B2 → Disjoint T2 A) →
      (∀ A ∈ M, A ≠ B1 → A ≠ B2 → Disjoint T3 A) → False := by
    intro B1 hB1M B2 hB2M hB12 T1 hT1K T2 hT2K T3 hT3K hd12 hd13 hd23 hT1M hT2M hT3M
    have hne_of_disj : ∀ X Y : Finset (Fin 21), X ∈ K → Disjoint X Y → X ≠ Y := fun X Y hXK hd heq => by
      subst heq; obtain ⟨v, hv⟩ := card_pos.mp (by rw [unif X hXK]; omega : 0 < X.card)
      exact disjoint_left.mp hd hv hv
    let M' := (M.erase B1).erase B2
    have hnot : ∀ T ∈ K, (∀ A ∈ M, A ≠ B1 → A ≠ B2 → Disjoint T A) → T ∉ M' := fun T hTK hTM hmem => by
      have h1 := mem_of_mem_erase hmem
      exact hne_of_disj T T hTK (hTM T (mem_of_mem_erase h1) (ne_of_mem_erase h1) (ne_of_mem_erase hmem)) rfl
    apply hno6
    refine ⟨insert T1 (insert T2 (insert T3 M')), ?_, ?_, ?_⟩
    · intro X hX; simp only [M', mem_insert, mem_erase] at hX
      rcases hX with rfl | rfl | rfl | ⟨_, _, hXM⟩; exact hT1K; exact hT2K; exact hT3K; exact hMsub hXM
    · rw [card_insert_of_notMem (by simp [hne_of_disj T1 T2 hT1K hd12, hne_of_disj T1 T3 hT1K hd13, hnot T1 hT1K hT1M]),
        card_insert_of_notMem (by simp [hne_of_disj T2 T3 hT2K hd23, hnot T2 hT2K hT2M]),
        card_insert_of_notMem (hnot T3 hT3K hT3M),
        card_erase_of_mem (mem_erase.mpr ⟨hB12.symm, hB2M⟩), card_erase_of_mem hB1M, hMc]
    · intro X hX Y hY hXY
      simp only [M', mem_insert, mem_erase] at hX hY
      rcases hX with rfl | rfl | rfl | ⟨hX2, hX1, hXM⟩ <;> rcases hY with rfl | rfl | rfl | ⟨hY2, hY1, hYM⟩
      · exact (hXY rfl).elim
      · exact hd12
      · exact hd13
      · exact hT1M Y hYM hY1 hY2
      · exact hd12.symm
      · exact (hXY rfl).elim
      · exact hd23
      · exact hT2M Y hYM hY1 hY2
      · exact hd13.symm
      · exact hd23.symm
      · exact (hXY rfl).elim
      · exact hT3M Y hYM hY1 hY2
      · exact (hT1M X hXM hX1 hX2).symm
      · exact (hT2M X hXM hX1 hX2).symm
      · exact (hT3M X hXM hX1 hX2).symm
      · exact hMdisj X hXM Y hYM hXY
  -- Step 2: Label M (Fin 5), U = univ \ V_M (Fin 6), and each B_i (Fin 3)
  let VM : Finset (Fin 21) := M.biUnion id
  have hVM_card : VM.card = 15 := by
    dsimp only [VM]
    have hpw : (M : Set (Finset (Fin 21))).PairwiseDisjoint id := fun X hX Y hY hne => hMdisj X hX Y hY hne
    rw [card_biUnion hpw]
    dsimp only [id]
    rw [sum_congr rfl fun X hX => unif X (hMsub hX), sum_const, smul_eq_mul, hMc]
  let U : Finset (Fin 21) := univ \ VM
  have hU_card : U.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hVM_card]
  let eM : Fin 5 ≃ {A // A ∈ M} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hMc])).symm
  let eU : Fin 6 ≃ {v // v ∈ U} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hU_card])).symm
  let blk (i : Fin 5) : Finset (Fin 21) := (eM i).1
  let vU (u : Fin 6) : Fin 21 := (eU u).1
  have hblk_M : ∀ i, blk i ∈ M := fun i => (eM i).2
  have hblk_inj : Function.Injective blk := fun i j h => eM.injective (Subtype.ext h)
  have hvU_U : ∀ u, vU u ∈ U := fun u => (eU u).2
  have hvU_inj : Function.Injective vU := fun u1 u2 h => eU.injective (Subtype.ext h)
  have hno_T_in_U : ∀ T ∈ K, ¬ (T ⊆ U) := fun T hTK hsub => by
    have hT_disj : ∀ A ∈ M, Disjoint T A := fun A hAM => by
      rw [disjoint_left]; intro v hvT hvA
      exact (mem_sdiff.mp (hsub hvT)).2 (mem_biUnion.mpr ⟨A, hAM, hvA⟩)
    have hT_notM : T ∉ M := fun hTM => by
      obtain ⟨v, hv⟩ := card_pos.mp (by rw [unif T hTK]; omega : 0 < T.card)
      exact disjoint_left.mp (hT_disj T hTM) hv hv
    apply hno6
    refine ⟨insert T M, fun X hX => by rcases mem_insert.mp hX with rfl | hXM; exact hTK; exact hMsub hXM,
      by rw [card_insert_of_notMem hT_notM, hMc], fun X hX Y hY hXY => ?_⟩
    rcases mem_insert.mp hX with rfl | hXM <;> rcases mem_insert.mp hY with rfl | hYM
    · exact (hXY rfl).elim
    · exact hT_disj Y hYM
    · exact (hT_disj X hXM).symm
    · exact hMdisj X hXM Y hYM hXY
  let eB (i : Fin 5) : Fin 3 ≃ {v // v ∈ blk i} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, unif (blk i) (hMsub (hblk_M i))])).symm
  let vB0 (i : Fin 5) (c : Fin 3) : Fin 21 := (eB i c).1
  have hvB0_mem : ∀ i c, vB0 i c ∈ blk i := fun i c => (eB i c).2
  have hvB0_inj : ∀ i1 c1 i2 c2, vB0 i1 c1 = vB0 i2 c2 → i1 = i2 ∧ c1 = c2 := by
    intro i1 c1 i2 c2 heq
    have hi : i1 = i2 := by
      by_contra hne
      exact disjoint_left.mp (hMdisj (blk i1) (hblk_M i1) (blk i2) (hblk_M i2) (hblk_inj.ne hne))
        (hvB0_mem i1 c1) (heq ▸ hvB0_mem i2 c2)
    subst hi; exact ⟨rfl, (eB i1).injective (Subtype.ext heq)⟩
  have hvB0_ne_vU : ∀ i c u, vB0 i c ≠ vU u := fun i c u h =>
    (mem_sdiff.mp (hvU_U u)).2 (h ▸ mem_biUnion.mpr ⟨blk i, hblk_M i, hvB0_mem i c⟩)
  have hv_part : ∀ v : Fin 21, (∃ u : Fin 6, vU u = v) ∨ (∃ i : Fin 5, ∃ c : Fin 3, vB0 i c = v) := by
    intro v
    by_cases hvU : v ∈ U
    · exact Or.inl ⟨eU.symm ⟨v, hvU⟩, by simp [vU]⟩
    · have hvM : v ∈ VM := by
        by_contra h; exact hvU (mem_sdiff.mpr ⟨mem_univ v, h⟩)
      obtain ⟨A, hAM, hvA⟩ := mem_biUnion.mp hvM
      let i := eM.symm ⟨A, hAM⟩
      have hAi : blk i = A := by simp [blk, i]
      exact Or.inr ⟨i, (eB i).symm ⟨v, hAi.symm ▸ hvA⟩, by simp [vB0]⟩
  -- Step 3: For each edge e : Fin 15 on U, its pairTriple T_e has a unique 3rd vertex in some blk i!
  obtain ⟨hE, hP, _, _⟩ := edge_props_all
  let uOfE (e : Fin 15) : Fin 6 := ⟨E19N21STS21.M.edgeU e.1, by have := hE e.1 e.2; omega⟩
  let vOfE (e : Fin 15) : Fin 6 := ⟨E19N21STS21.M.edgeV e.1, (hE e.1 e.2).2.1⟩
  have huv_ne : ∀ e : Fin 15, vU (uOfE e) ≠ vU (vOfE e) := fun e h => by
    have := congrArg Fin.val (hvU_inj h); dsimp [uOfE, vOfE] at this; have := (hE e.1 e.2).1; omega
  let edgeT (e : Fin 15) : Finset (Fin 21) := pairTriple (vU (uOfE e)) (vU (vOfE e)) (huv_ne e)
  have hedgeT_spec : ∀ e : Fin 15, edgeT e ∈ K ∧ vU (uOfE e) ∈ edgeT e ∧ vU (vOfE e) ∈ edgeT e :=
    fun e => hpt_spec _ _ (huv_ne e)
  have hedgeT_third : ∀ e : Fin 15, ∃! p : Fin 5 × Fin 3,
      edgeT e = {vU (uOfE e), vU (vOfE e), vB0 p.1 p.2} := by
    intro e
    obtain ⟨hTK, huT, hvT⟩ := hedgeT_spec e
    have hrem_card : (((edgeT e).erase (vU (uOfE e))).erase (vU (vOfE e))).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨(huv_ne e).symm, hvT⟩), card_erase_of_mem huT, unif _ hTK]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hrem_card
    have hw_mem : w ∈ ((edgeT e).erase (vU (uOfE e))).erase (vU (vOfE e)) := hw_eq ▸ by simp
    have hwT : w ∈ edgeT e := mem_of_mem_erase (mem_of_mem_erase hw_mem)
    have hT_eq : edgeT e = {vU (uOfE e), vU (vOfE e), w} := by
      ext x; simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        by_cases h1 : x = vU (uOfE e); exact Or.inl h1
        by_cases h2 : x = vU (vOfE e); exact Or.inr (Or.inl h2)
        have : x ∈ ({w} : Finset (Fin 21)) := hw_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩
        exact Or.inr (Or.inr (mem_singleton.mp this))
      · rintro (rfl | rfl | rfl); exact huT; exact hvT; exact hwT
    have hw_notU : w ∉ U := fun hwU => hno_T_in_U (edgeT e) hTK (by
      rw [hT_eq]; intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl; exact hvU_U _; exact hvU_U _; exact hwU)
    rcases hv_part w with ⟨u, huw⟩ | ⟨i, c, hwc⟩
    · exact (hw_notU (huw ▸ hvU_U u)).elim
    · refine ⟨(i, c), by dsimp only; rw [hwc]; exact hT_eq, fun p hT' => ?_⟩
      rcases p with ⟨i', c'⟩
      have hmem' : vB0 i' c' ∈ edgeT e := by rw [hT']; simp
      rw [hT_eq, ← hwc] at hmem'; simp only [mem_insert, mem_singleton] at hmem'
      rcases hmem' with h1 | h2 | h3
      · exact (hvB0_ne_vU i' c' _ h1).elim
      · exact (hvB0_ne_vU i' c' _ h2).elim
      · obtain ⟨rfl, rfl⟩ := hvB0_inj i' c' i c h3; rfl
  -- Step 4: Build rawMask i c and apply validTriples_sound to align canonical colors!
  let rawMask (i : Fin 5) (c : Fin 3) : ℕ :=
    ∑ e ∈ (Finset.range 15).filter fun e => ∃ he : e < 15, vB0 i c ∈ edgeT ⟨e, he⟩, 2 ^ e
  have hraw_bit : ∀ i c e, E19N21STS21.M.bitSet (rawMask i c) e = true ↔ ∃ he : e < 15, vB0 i c ∈ edgeT ⟨e, he⟩ := fun i c e => by
    simp only [rawMask, bitSet_sum_finset, decide_eq_true_eq, mem_filter, mem_range]
    constructor
    · rintro ⟨he, _, hm⟩; exact ⟨he, hm⟩
    · rintro ⟨he, hm⟩; exact ⟨he, he, hm⟩
  have hraw_lt : ∀ i c, rawMask i c < 32768 := fun i c =>
    lt_two_pow_of_bitSet_false (k := 15) fun e he => by
      cases hb : E19N21STS21.M.bitSet (rawMask i c) e; rfl
      obtain ⟨hlt, _⟩ := (hraw_bit i c e).mp hb; omega
  have hraw_match : ∀ i c, ∀ e1 < 15, ∀ e2 < 15, e1 ≠ e2 →
      E19N21STS21.M.bitSet (rawMask i c) e1 = true → E19N21STS21.M.bitSet (rawMask i c) e2 = true → E19N21STS21.M.edgesDisj e1 e2 = true := by
    intro i c e1 he1 e2 he2 hne hb1 hb2
    obtain ⟨_, hm1⟩ := (hraw_bit i c e1).mp hb1
    obtain ⟨_, hm2⟩ := (hraw_bit i c e2).mp hb2
    have hnot_share : ∀ u : Fin 6, ¬ (vU u ∈ edgeT ⟨e1, he1⟩ ∧ vU u ∈ edgeT ⟨e2, he2⟩) := fun u ⟨hu1, hu2⟩ => by
      have heq_T : edgeT ⟨e1, he1⟩ = edgeT ⟨e2, he2⟩ :=
        (hpt_uniq (vU u) (vB0 i c) (hvB0_ne_vU i c u).symm _ (hedgeT_spec ⟨e1, he1⟩).1 hu1 hm1).trans
        (hpt_uniq (vU u) (vB0 i c) (hvB0_ne_vU i c u).symm _ (hedgeT_spec ⟨e2, he2⟩).1 hu2 hm2).symm
      obtain ⟨p1, hT1, _⟩ := hedgeT_third ⟨e1, he1⟩
      obtain ⟨p2, hT2, _⟩ := hedgeT_third ⟨e2, he2⟩
      have hu2_in : vU (uOfE ⟨e2, he2⟩) ∈ edgeT ⟨e1, he1⟩ := heq_T ▸ (hedgeT_spec ⟨e2, he2⟩).2.1
      have hv2_in : vU (vOfE ⟨e2, he2⟩) ∈ edgeT ⟨e1, he1⟩ := heq_T ▸ (hedgeT_spec ⟨e2, he2⟩).2.2
      rw [hT1] at hu2_in hv2_in; simp only [mem_insert, mem_singleton] at hu2_in hv2_in
      have hu2_eq : uOfE ⟨e2, he2⟩ = uOfE ⟨e1, he1⟩ ∨ uOfE ⟨e2, he2⟩ = vOfE ⟨e1, he1⟩ := by
        rcases hu2_in with h | h | h
        · exact Or.inl (hvU_inj h)
        · exact Or.inr (hvU_inj h)
        · exact (hvB0_ne_vU p1.1 p1.2 _ h.symm).elim
      have hv2_eq : vOfE ⟨e2, he2⟩ = uOfE ⟨e1, he1⟩ ∨ vOfE ⟨e2, he2⟩ = vOfE ⟨e1, he1⟩ := by
        rcases hv2_in with h | h | h
        · exact Or.inl (hvU_inj h)
        · exact Or.inr (hvU_inj h)
        · exact (hvB0_ne_vU p1.1 p1.2 _ h.symm).elim
      have he12 : E19N21STS21.M.edgeU e1 < E19N21STS21.M.edgeV e1 ∧ E19N21STS21.M.edgeU e2 < E19N21STS21.M.edgeV e2 := ⟨(hE e1 he1).1, (hE e2 he2).1⟩
      have h1e : E19N21STS21.M.edgeU e2 = E19N21STS21.M.edgeU e1 ∧ E19N21STS21.M.edgeV e2 = E19N21STS21.M.edgeV e1 := by
        rcases hu2_eq with h1 | h1 <;> rcases hv2_eq with h2 | h2 <;>
        · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; dsimp [uOfE, vOfE] at h1v h2v; omega
      exact hne (by rw [← (hE e1 he1).2.2.1, ← (hE e2 he2).2.2.1, h1e.1, h1e.2])
    unfold E19N21STS21.M.edgesDisj; simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_decide, decide_eq_false_iff_not]
    refine ⟨⟨⟨fun h => hnot_share (uOfE ⟨e1, he1⟩) ⟨(hedgeT_spec ⟨e1, he1⟩).2.1, ?_⟩,
              fun h => hnot_share (uOfE ⟨e1, he1⟩) ⟨(hedgeT_spec ⟨e1, he1⟩).2.1, ?_⟩⟩,
              fun h => hnot_share (vOfE ⟨e1, he1⟩) ⟨(hedgeT_spec ⟨e1, he1⟩).2.2, ?_⟩⟩,
              fun h => hnot_share (vOfE ⟨e1, he1⟩) ⟨(hedgeT_spec ⟨e1, he1⟩).2.2, ?_⟩⟩
    · have : uOfE ⟨e1, he1⟩ = uOfE ⟨e2, he2⟩ := Fin.ext h; rw [this]; exact (hedgeT_spec ⟨e2, he2⟩).2.1
    · have : uOfE ⟨e1, he1⟩ = vOfE ⟨e2, he2⟩ := Fin.ext h; rw [this]; exact (hedgeT_spec ⟨e2, he2⟩).2.2
    · have : vOfE ⟨e1, he1⟩ = uOfE ⟨e2, he2⟩ := Fin.ext h; rw [this]; exact (hedgeT_spec ⟨e2, he2⟩).2.1
    · have : vOfE ⟨e1, he1⟩ = vOfE ⟨e2, he2⟩ := Fin.ext h; rw [this]; exact (hedgeT_spec ⟨e2, he2⟩).2.2
  have hraw_disj : ∀ i1 c1 i2 c2, (i1, c1) ≠ (i2, c2) → ∀ e < 15, !(E19N21STS21.M.bitSet (rawMask i1 c1) e && E19N21STS21.M.bitSet (rawMask i2 c2) e) = true := by
    intro i1 c1 i2 c2 hne e he
    by_contra h
    have h12 : E19N21STS21.M.bitSet (rawMask i1 c1) e = true ∧ E19N21STS21.M.bitSet (rawMask i2 c2) e = true := by
      revert h; cases E19N21STS21.M.bitSet (rawMask i1 c1) e <;> cases E19N21STS21.M.bitSet (rawMask i2 c2) e <;> simp
    obtain ⟨_, hm1⟩ := (hraw_bit i1 c1 e).mp h12.1
    obtain ⟨_, hm2⟩ := (hraw_bit i2 c2 e).mp h12.2
    obtain ⟨p, hTp, _⟩ := hedgeT_third ⟨e, he⟩
    rw [hTp] at hm1 hm2; simp only [mem_insert, mem_singleton] at hm1 hm2
    have h1 : (i1, c1) = p := by
      rcases hm1 with h | h | h
      · exact (hvB0_ne_vU i1 c1 _ h).elim
      · exact (hvB0_ne_vU i1 c1 _ h).elim
      · obtain ⟨ha, hb⟩ := hvB0_inj i1 c1 p.1 p.2 h; exact Prod.ext ha hb
    have h2 : (i2, c2) = p := by
      rcases hm2 with h | h | h
      · exact (hvB0_ne_vU i2 c2 _ h).elim
      · exact (hvB0_ne_vU i2 c2 _ h).elim
      · obtain ⟨ha, hb⟩ := hvB0_inj i2 c2 p.1 p.2 h; exact Prod.ext ha hb
    exact hne (h1.trans h2.symm)
  have hraw_cross : ∀ i c1 c2, c1 ≠ c2 → ∀ e1 < 15, ∀ e2 < 15,
      E19N21STS21.M.bitSet (rawMask i c1) e1 = true → E19N21STS21.M.bitSet (rawMask i c2) e2 = true → E19N21STS21.M.edgesDisj e1 e2 = false := by
    intro i c1 c2 hne e1 he1 e2 he2 hb1 hb2
    cases hd : E19N21STS21.M.edgesDisj e1 e2; rfl
    exfalso
    obtain ⟨_, hm1⟩ := (hraw_bit i c1 e1).mp hb1
    obtain ⟨_, hm2⟩ := (hraw_bit i c2 e2).mp hb2
    obtain ⟨p1, hT1, _⟩ := hedgeT_third ⟨e1, he1⟩
    obtain ⟨p2, hT2, _⟩ := hedgeT_third ⟨e2, he2⟩
    have hp1 : p1 = (i, c1) := by
      rw [hT1] at hm1; simp only [mem_insert, mem_singleton] at hm1
      rcases hm1 with h | h | h; exact (hvB0_ne_vU i c1 _ h).elim; exact (hvB0_ne_vU i c1 _ h).elim
      obtain ⟨ha, hb⟩ := hvB0_inj i c1 p1.1 p1.2 h; exact Prod.ext ha.symm hb.symm
    have hp2 : p2 = (i, c2) := by
      rw [hT2] at hm2; simp only [mem_insert, mem_singleton] at hm2
      rcases hm2 with h | h | h; exact (hvB0_ne_vU i c2 _ h).elim; exact (hvB0_ne_vU i c2 _ h).elim
      obtain ⟨ha, hb⟩ := hvB0_inj i c2 p2.1 p2.2 h; exact Prod.ext ha.symm hb.symm
    rw [hp1] at hT1; rw [hp2] at hT2
    unfold E19N21STS21.M.edgesDisj at hd
    simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_decide, decide_eq_false_iff_not] at hd
    have hdisj12 : Disjoint (edgeT ⟨e1, he1⟩) (edgeT ⟨e2, he2⟩) := by
      rw [hT1, hT2, disjoint_left]; intro x hx1 hx2
      simp only [mem_insert, mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
      · exact hd.1.1.1 (congrArg Fin.val (hvU_inj h))
      · exact hd.1.1.2 (congrArg Fin.val (hvU_inj h))
      · exact hvB0_ne_vU i c2 _ h.symm
      · exact hd.1.2 (congrArg Fin.val (hvU_inj h))
      · exact hd.2 (congrArg Fin.val (hvU_inj h))
      · exact hvB0_ne_vU i c2 _ h.symm
      · exact hvB0_ne_vU i c1 _ h
      · exact hvB0_ne_vU i c1 _ h
      · exact hne (hvB0_inj i c1 i c2 h).2
    have hdisj_other : ∀ e (he : e < 15) c, edgeT ⟨e, he⟩ = {vU (uOfE ⟨e, he⟩), vU (vOfE ⟨e, he⟩), vB0 i c} →
        ∀ A ∈ M, A ≠ blk i → Disjoint (edgeT ⟨e, he⟩) A := fun e he c hTe A hAM hneA => by
      rw [hTe, disjoint_left]; intro x hx hxA
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (mem_sdiff.mp (hvU_U _)).2 (mem_biUnion.mpr ⟨A, hAM, hxA⟩)
      · exact (mem_sdiff.mp (hvU_U _)).2 (mem_biUnion.mpr ⟨A, hAM, hxA⟩)
      · exact disjoint_left.mp (hMdisj (blk i) (hblk_M i) A hAM hneA.symm) (hvB0_mem i c) hxA
    have hne12 : edgeT ⟨e1, he1⟩ ≠ edgeT ⟨e2, he2⟩ := fun h => by
      obtain ⟨v, hv⟩ := card_pos.mp (by rw [unif _ (hedgeT_spec ⟨e1, he1⟩).1]; omega : 0 < (edgeT ⟨e1, he1⟩).card)
      exact disjoint_left.mp hdisj12 hv (h ▸ hv)
    exact no_swap_1_to_2 (blk i) (hblk_M i) (edgeT ⟨e1, he1⟩) (hedgeT_spec ⟨e1, he1⟩).1
      (edgeT ⟨e2, he2⟩) (hedgeT_spec ⟨e2, he2⟩).1 hne12 hdisj12
      (hdisj_other e1 he1 c1 hT1) (hdisj_other e2 he2 c2 hT2)
  -- Apply validTriples_sound to each block i : Fin 5!
  let mBlk (i : Fin 5) : ℕ := rawMask i 0 + rawMask i 1 + rawMask i 2
  have hvt : ∀ i : Fin 5, E19N21STS21.M.isValidMask (mBlk i) = true ∧
      ∃ σ : Equiv.Perm (Fin 3),
        E19N21STS21.M.colorMask (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (mBlk i))) (σ 0).1 = rawMask i 0 ∧
        E19N21STS21.M.colorMask (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (mBlk i))) (σ 1).1 = rawMask i 1 ∧
        E19N21STS21.M.colorMask (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (mBlk i))) (σ 2).1 = rawMask i 2 := fun i =>
    validTriples_sound (hraw_lt i 0) (hraw_lt i 1) (hraw_lt i 2)
      (hraw_match i 0) (hraw_match i 1) (hraw_match i 2)
      (hraw_disj i 0 i 1 (by simp)) (hraw_disj i 0 i 2 (by simp)) (hraw_disj i 1 i 2 (by simp))
      (hraw_cross i 0 1 (by decide)) (hraw_cross i 0 2 (by decide)) (hraw_cross i 1 2 (by decide))
  let σB (i : Fin 5) : Equiv.Perm (Fin 3) := Classical.choose (hvt i).2
  have hσB : ∀ i c, E19N21STS21.M.colorMask (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (mBlk i))) c.1 = rawMask i ((σB i).symm c) := by
    intro i c
    have hs := Classical.choose_spec (hvt i).2
    have hall : ∀ x : Fin 3, E19N21STS21.M.colorMask (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (mBlk i))) (σB i x).1 = rawMask i x := fun x => by
      fin_cases x; exact hs.1; exact hs.2.1; exact hs.2.2
    simpa using hall ((σB i).symm c)
  -- Re-indexed vertices of blk i aligned with canonical colors!
  let vB (i : Fin 5) (c : Fin 3) : Fin 21 := vB0 i ((σB i).symm c)
  have hvB_mem : ∀ i c, vB i c ∈ blk i := fun i c => hvB0_mem i ((σB i).symm c)
  have hvB_inj : ∀ i1 c1 i2 c2, vB i1 c1 = vB i2 c2 → i1 = i2 ∧ c1 = c2 := fun i1 c1 i2 c2 h => by
    obtain ⟨rfl, hc⟩ := hvB0_inj i1 _ i2 _ h
    exact ⟨rfl, (σB i1).symm.injective hc⟩
  have hvB_ne_vU : ∀ i c u, vB i c ≠ vU u := fun i c u => hvB0_ne_vU i _ u
  have hvB_part : ∀ v : Fin 21, (∃ u : Fin 6, vU u = v) ∨ (∃ i : Fin 5, ∃ c : Fin 3, vB i c = v) := fun v => by
    rcases hv_part v with hu | ⟨i, c, rfl⟩
    · exact Or.inl hu
    · exact Or.inr ⟨i, σB i c, by simp [vB]⟩
  have hcol_bit : ∀ i c e, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (mBlk i))) c.1) e = true ↔
      ∃ he : e < 15, vB i c ∈ edgeT ⟨e, he⟩ := fun i c e => by
    rw [hσB i c]; exact hraw_bit i ((σB i).symm c) e
  have hblk_bit : ∀ i e, E19N21STS21.M.bitSet (mBlk i) e = true ↔ ∃ c : Fin 3, ∃ he : e < 15, vB i c ∈ edgeT ⟨e, he⟩ := fun i e => by
    constructor
    · intro hb; obtain ⟨c, hbc⟩ := valid_color_partition (hvt i).1 hb; exact ⟨c, (hcol_bit i c e).mp hbc⟩
    · rintro ⟨c, he, hm⟩; exact (valid_color_subset (hvt i).1 c ((hcol_bit i c e).mpr ⟨he, hm⟩)).2
  have hB_ok : ∀ i, IsColBlock (mBlk i) := fun i =>
    ⟨(hvt i).1,
      fun c e1 he1 e2 he2 hne hb1 hb2 => by
        rw [hσB i c] at hb1 hb2; exact hraw_match i ((σB i).symm c) e1 he1 e2 he2 hne hb1 hb2,
      fun c1 c2 hne e1 he1 e2 he2 hb1 hb2 => by
        rw [hσB i c1] at hb1; rw [hσB i c2] at hb2
        exact hraw_cross i ((σB i).symm c1) ((σB i).symm c2) ((σB i).symm.injective.ne hne) e1 he1 e2 he2 hb1 hb2⟩
  -- Step 5: Build FiveBlockCfg and derive False!
  let hasT1 (u : Fin 6) (i : Fin 5) (ci : Fin 3) (j : Fin 5) (cj : Fin 3) : Prop :=
    i ≠ j ∧ ({vU u, vB i ci, vB j cj} : Finset (Fin 21)) ∈ K
  have hT1_sym : ∀ u i ci j cj, hasT1 u i ci j cj ↔ hasT1 u j cj i ci := fun u i ci j cj => by
    have heq : ({vU u, vB i ci, vB j cj} : Finset (Fin 21)) = {vU u, vB j cj, vB i ci} := by
      ext x; simp only [mem_insert, mem_singleton]
      constructor <;> rintro (h | h | h) <;> simp [h]
    simp only [hasT1, heq, ne_comm]
  have hpm_none : ∀ u i ci,
      (∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (mBlk i))) ci.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1)) →
      ∀ j cj, ¬ hasT1 u i ci j cj := by
    rintro u i ci ⟨e, hbe, huv⟩ j cj ⟨hij, hTK⟩
    obtain ⟨_, hmem_e⟩ := (hcol_bit i ci e.1).mp hbe
    have hu_in_e : vU u ∈ edgeT e := by
      rcases huv with h | h
      · have : u = uOfE e := Fin.ext h.symm; rw [this]; exact (hedgeT_spec e).2.1
      · have : u = vOfE e := Fin.ext h.symm; rw [this]; exact (hedgeT_spec e).2.2
    have hTeq : ({vU u, vB i ci, vB j cj} : Finset (Fin 21)) = edgeT e :=
      (hpt_uniq (vU u) (vB i ci) (hvB_ne_vU i ci u).symm _ hTK (by simp) (by simp)).trans
      (hpt_uniq (vU u) (vB i ci) (hvB_ne_vU i ci u).symm _ (hedgeT_spec e).1 hu_in_e hmem_e).symm
    obtain ⟨p, hTp, _⟩ := hedgeT_third e
    have hbj_in : vB j cj ∈ edgeT e := by rw [← hTeq]; simp
    have hbi_in : vB i ci ∈ edgeT e := hmem_e
    rw [hTp] at hbj_in hbi_in; simp only [mem_insert, mem_singleton] at hbj_in hbi_in
    have h1 : vB i ci = vB0 p.1 p.2 := by
      rcases hbi_in with h | h | h; exact (hvB_ne_vU i ci _ h).elim; exact (hvB_ne_vU i ci _ h).elim; exact h
    have h2 : vB j cj = vB0 p.1 p.2 := by
      rcases hbj_in with h | h | h; exact (hvB_ne_vU j cj _ h).elim; exact (hvB_ne_vU j cj _ h).elim; exact h
    exact hij (hvB_inj i ci j cj (h1.trans h2.symm)).1
  have hpm_exist : ∀ u i ci,
      (¬ ∃ e : Fin 15, E19N21STS21.M.bitSet (E19N21STS21.M.colorMask (E19N21STS21.M.getInfoPacked (E19N21STS21.M.maskToId (mBlk i))) ci.1) e.1 = true ∧ (E19N21STS21.M.edgeU e.1 = u.1 ∨ E19N21STS21.M.edgeV e.1 = u.1)) →
      ∃! p : Fin 5 × Fin 3, hasT1 u i ci p.1 p.2 := by
    intro u i ci hno
    let T := pairTriple (vU u) (vB i ci) (hvB_ne_vU i ci u).symm
    obtain ⟨hTK, huT, hbiT⟩ := hpt_spec (vU u) (vB i ci) (hvB_ne_vU i ci u).symm
    have hrem : ((T.erase (vU u)).erase (vB i ci)).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hvB_ne_vU i ci u, hbiT⟩), card_erase_of_mem huT, unif T hTK]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hrem
    have hw_mem : w ∈ (T.erase (vU u)).erase (vB i ci) := hw_eq ▸ by simp
    have hwT : w ∈ T := mem_of_mem_erase (mem_of_mem_erase hw_mem)
    have hwu : w ≠ vU u := ne_of_mem_erase (mem_of_mem_erase hw_mem)
    have hwb : w ≠ vB i ci := ne_of_mem_erase hw_mem
    have hTeq : T = {vU u, vB i ci, w} := by
      ext x; simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        by_cases h1 : x = vU u; exact Or.inl h1
        by_cases h2 : x = vB i ci; exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr (mem_singleton.mp (hw_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩)))
      · rintro (rfl | rfl | rfl); exact huT; exact hbiT; exact hwT
    rcases hvB_part w with ⟨u', rfl⟩ | ⟨j, cj, rfl⟩
    · exfalso
      have huu' : u.1 ≠ u'.1 := fun h => hwu (congrArg vU (Fin.ext h.symm))
      obtain ⟨he_lt, huv_p⟩ := hP u.1 u.2 u'.1 u'.2 huu'
      let e : Fin 15 := ⟨E19N21STS21.M.edgeIdx u.1 u'.1, he_lt⟩
      have hu_in_e : vU u ∈ edgeT e := by
        rcases huv_p with ⟨h1, _⟩ | ⟨_, h2⟩
        · have : u = uOfE e := Fin.ext h1.symm; rw [this]; exact (hedgeT_spec e).2.1
        · have : u = vOfE e := Fin.ext h2.symm; rw [this]; exact (hedgeT_spec e).2.2
      have hu'_in_e : vU u' ∈ edgeT e := by
        rcases huv_p with ⟨_, h2⟩ | ⟨h1, _⟩
        · have : u' = vOfE e := Fin.ext h2.symm; rw [this]; exact (hedgeT_spec e).2.2
        · have : u' = uOfE e := Fin.ext h1.symm; rw [this]; exact (hedgeT_spec e).2.1
      have hTe_eq : edgeT e = T :=
        (hpt_uniq (vU u) (vU u') hwu.symm _ (hedgeT_spec e).1 hu_in_e hu'_in_e).trans
        (hpt_uniq (vU u) (vU u') hwu.symm _ hTK huT hwT).symm
      apply hno
      refine ⟨e, (hcol_bit i ci e.1).mpr ⟨he_lt, hTe_eq.symm ▸ hbiT⟩, ?_⟩
      rcases huv_p with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
    · have hij : i ≠ j := by
        intro heq; subst heq
        have hTb : T = blk i :=
          (hpt_uniq (vB i ci) (vB i cj) hwb.symm _ hTK hbiT hwT).trans
          (hpt_uniq (vB i ci) (vB i cj) hwb.symm _ (hMsub (hblk_M i)) (hvB_mem i ci) (hvB_mem i cj)).symm
        exact hvB_ne_vU i (σB i ((eB i).symm ⟨vU u, hTb ▸ huT⟩)) u (by simp [vB, vB0])
      refine ⟨(j, cj), ⟨hij, hTeq ▸ hTK⟩, fun ⟨j', cj'⟩ ⟨hj'ne, hT'K⟩ => ?_⟩
      have hT'_eq : ({vU u, vB i ci, vB j' cj'} : Finset (Fin 21)) = T :=
        hpt_uniq (vU u) (vB i ci) (hvB_ne_vU i ci u).symm _ hT'K (by simp) (by simp)
      have hmem' : vB j' cj' ∈ T := by rw [← hT'_eq]; simp
      rw [hTeq] at hmem'; simp only [mem_insert, mem_singleton] at hmem'
      rcases hmem' with h1 | h2 | h3
      · exact (hvB_ne_vU j' cj' u h1).elim
      · exact (hj'ne (hvB_inj j' cj' i ci h2).1.symm).elim
      · obtain ⟨rfl, rfl⟩ := hvB_inj j' cj' j cj h3; rfl
  let cfg : FiveBlockCfg :=
    { m := mBlk
      hB := hB_ok
      hdisj := fun i j hij => by
        rw [masksDisj15_iff]; intro e he
        by_contra h
        have h12 : E19N21STS21.M.bitSet (mBlk i) e = true ∧ E19N21STS21.M.bitSet (mBlk j) e = true := by
          revert h; cases E19N21STS21.M.bitSet (mBlk i) e <;> cases E19N21STS21.M.bitSet (mBlk j) e <;> simp
        obtain ⟨ci, _, hmi⟩ := (hblk_bit i e).mp h12.1
        obtain ⟨cj, _, hmj⟩ := (hblk_bit j e).mp h12.2
        have hd := hraw_disj i ((σB i).symm ci) j ((σB j).symm cj) (fun h' => hij (congrArg Prod.fst h')) e he
        rw [(hraw_bit i _ e).mpr ⟨he, hmi⟩, (hraw_bit j _ e).mpr ⟨he, hmj⟩] at hd; simp at hd
      hpart := fun e he => by
        obtain ⟨⟨i, c⟩, hTp, _⟩ := hedgeT_third ⟨e, he⟩
        refine ⟨i, (hblk_bit i e).mpr ⟨σB i c, he, ?_⟩⟩
        rw [hTp]; simp [vB]
      hasT1 := hasT1
      hsym := hT1_sym
      hne_blk := fun _ _ _ _ _ h => h.1
      hT1_valid := fun i j hij => by
        have hdisj_edge_other : ∀ (b : Fin 5) (c : Fin 3) (e : Fin 15), vB b c ∈ edgeT e →
            ∀ A ∈ M, A ≠ blk b → Disjoint (edgeT e) A := fun b c e hmem A hAM hneA => by
          obtain ⟨p, hTp, _⟩ := hedgeT_third e
          have hp : vB0 p.1 p.2 = vB b c := by
            rw [hTp] at hmem; simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with h | h | h; exact (hvB_ne_vU b c _ h).elim; exact (hvB_ne_vU b c _ h).elim; exact h.symm
          rw [hTp, hp, disjoint_left]; intro x hx hxA
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact (mem_sdiff.mp (hvU_U _)).2 (mem_biUnion.mpr ⟨A, hAM, hxA⟩)
          · exact (mem_sdiff.mp (hvU_U _)).2 (mem_biUnion.mpr ⟨A, hAM, hxA⟩)
          · exact disjoint_left.mp (hMdisj (blk b) (hblk_M b) A hAM hneA.symm) (hvB_mem b c) hxA
        have hdisj_t1_other : ∀ (u : Fin 6) (ci cj : Fin 3),
            ∀ A ∈ M, A ≠ blk i → A ≠ blk j → Disjoint ({vU u, vB i ci, vB j cj} : Finset (Fin 21)) A := fun u ci cj A hAM hni hnj => by
          rw [disjoint_left]; intro x hx hxA; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact (mem_sdiff.mp (hvU_U _)).2 (mem_biUnion.mpr ⟨A, hAM, hxA⟩)
          · exact disjoint_left.mp (hMdisj (blk i) (hblk_M i) A hAM hni.symm) (hvB_mem i ci) hxA
          · exact disjoint_left.mp (hMdisj (blk j) (hblk_M j) A hAM hnj.symm) (hvB_mem j cj) hxA
        constructor
        · intro ⟨u, ci, cj⟩ ht
          have hT1 : hasT1 u i ci j cj := by simpa [FiveBlockCfg.T1Set] using ht
          refine ⟨fun hex => hpm_none u i ci hex j cj hT1,
            fun hex => hpm_none u j cj hex i ci ((hT1_sym u i ci j cj).mp hT1), ?_⟩
          rintro ⟨c1, hc1, e1, hbe1, hu1, hv1, c2, hc2, e2, hbe2, hu2, hv2, hde⟩
          obtain ⟨_, hm1⟩ := (hcol_bit i c1 e1.1).mp hbe1
          obtain ⟨_, hm2⟩ := (hcol_bit j c2 e2.1).mp hbe2
          obtain ⟨p1, hT1e, _⟩ := hedgeT_third e1
          obtain ⟨p2, hT2e, _⟩ := hedgeT_third e2
          have hp1 : vB0 p1.1 p1.2 = vB i c1 := by
            rw [hT1e] at hm1; simp only [mem_insert, mem_singleton] at hm1
            rcases hm1 with h | h | h; exact (hvB_ne_vU i c1 _ h).elim; exact (hvB_ne_vU i c1 _ h).elim; exact h.symm
          have hp2 : vB0 p2.1 p2.2 = vB j c2 := by
            rw [hT2e] at hm2; simp only [mem_insert, mem_singleton] at hm2
            rcases hm2 with h | h | h; exact (hvB_ne_vU j c2 _ h).elim; exact (hvB_ne_vU j c2 _ h).elim; exact h.symm
          rw [hp1] at hT1e; rw [hp2] at hT2e
          unfold E19N21STS21.M.edgesDisj at hde
          simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_decide, decide_eq_false_iff_not] at hde
          have hd12 : Disjoint (edgeT e1) (edgeT e2) := by
            rw [hT1e, hT2e, disjoint_left]; intro x hx1 hx2; simp only [mem_insert, mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
            · exact hde.1.1.1 (congrArg Fin.val (hvU_inj h))
            · exact hde.1.1.2 (congrArg Fin.val (hvU_inj h))
            · exact hvB_ne_vU j c2 _ h.symm
            · exact hde.1.2 (congrArg Fin.val (hvU_inj h))
            · exact hde.2 (congrArg Fin.val (hvU_inj h))
            · exact hvB_ne_vU j c2 _ h.symm
            · exact hvB_ne_vU i c1 _ h
            · exact hvB_ne_vU i c1 _ h
            · exact hij (hvB_inj i c1 j c2 h).1
          have hd13 : Disjoint (edgeT e1) ({vU u, vB i ci, vB j cj} : Finset (Fin 21)) := by
            rw [hT1e, disjoint_left]; intro x hx1 hx3; simp only [mem_insert, mem_singleton] at hx1 hx3
            rcases hx1 with rfl | rfl | rfl <;> rcases hx3 with h | h | h
            · exact hu1 (congrArg Fin.val (hvU_inj h))
            · exact hvB_ne_vU i ci _ h.symm
            · exact hvB_ne_vU j cj _ h.symm
            · exact hv1 (congrArg Fin.val (hvU_inj h))
            · exact hvB_ne_vU i ci _ h.symm
            · exact hvB_ne_vU j cj _ h.symm
            · exact hvB_ne_vU i c1 _ h
            · exact hc1 (hvB_inj i c1 i ci h).2
            · exact hij (hvB_inj i c1 j cj h).1
          have hd23 : Disjoint (edgeT e2) ({vU u, vB i ci, vB j cj} : Finset (Fin 21)) := by
            rw [hT2e, disjoint_left]; intro x hx2 hx3; simp only [mem_insert, mem_singleton] at hx2 hx3
            rcases hx2 with rfl | rfl | rfl <;> rcases hx3 with h | h | h
            · exact hu2 (congrArg Fin.val (hvU_inj h))
            · exact hvB_ne_vU i ci _ h.symm
            · exact hvB_ne_vU j cj _ h.symm
            · exact hv2 (congrArg Fin.val (hvU_inj h))
            · exact hvB_ne_vU i ci _ h.symm
            · exact hvB_ne_vU j cj _ h.symm
            · exact hvB_ne_vU j c2 _ h
            · exact hij.symm (hvB_inj j c2 i ci h).1
            · exact hc2 (hvB_inj j c2 j cj h).2
          exact no_swap_2_to_3 (blk i) (hblk_M i) (blk j) (hblk_M j) (hblk_inj.ne hij)
            (edgeT e1) (hedgeT_spec e1).1 (edgeT e2) (hedgeT_spec e2).1 _ hT1.2
            hd12 hd13 hd23
            (fun A hAM hni _ => hdisj_edge_other i c1 e1 hm1 A hAM hni)
            (fun A hAM _ hnj => hdisj_edge_other j c2 e2 hm2 A hAM hnj)
            (hdisj_t1_other u ci cj)
        · intro t1 ht1 t2 ht2 hne
          have h1 : hasT1 t1.1 i t1.2.1 j t1.2.2 := by simpa [FiveBlockCfg.T1Set] using ht1
          have h2 : hasT1 t2.1 i t2.2.1 j t2.2.2 := by simpa [FiveBlockCfg.T1Set] using ht2
          refine ⟨?_, ?_, ?_⟩
          · rintro ⟨hu, hc1 | hc2⟩
            · have hTeq : ({vU t1.1, vB i t1.2.1, vB j t1.2.2} : Finset (Fin 21)) = {vU t2.1, vB i t2.2.1, vB j t2.2.2} :=
                (hpt_uniq (vU t1.1) (vB i t1.2.1) (hvB_ne_vU i t1.2.1 t1.1).symm _ h1.2 (by simp) (by simp)).trans
                (hpt_uniq (vU t1.1) (vB i t1.2.1) (hvB_ne_vU i t1.2.1 t1.1).symm _ h2.2 (by rw [hu]; simp) (by rw [hc1]; simp)).symm
              have hmem : vB j t1.2.2 ∈ ({vU t2.1, vB i t2.2.1, vB j t2.2.2} : Finset (Fin 21)) := by rw [← hTeq]; simp
              simp only [mem_insert, mem_singleton] at hmem
              rcases hmem with h | h | h
              · exact (hvB_ne_vU j _ _ h).elim
              · exact (hij (hvB_inj j _ i _ h).1.symm).elim
              · exact hne (Prod.ext hu (Prod.ext hc1 (hvB_inj j _ j _ h).2))
            · have hTeq : ({vU t1.1, vB i t1.2.1, vB j t1.2.2} : Finset (Fin 21)) = {vU t2.1, vB i t2.2.1, vB j t2.2.2} :=
                (hpt_uniq (vU t1.1) (vB j t1.2.2) (hvB_ne_vU j t1.2.2 t1.1).symm _ h1.2 (by simp) (by simp)).trans
                (hpt_uniq (vU t1.1) (vB j t1.2.2) (hvB_ne_vU j t1.2.2 t1.1).symm _ h2.2 (by rw [hu]; simp) (by rw [hc2]; simp)).symm
              have hmem : vB i t1.2.1 ∈ ({vU t2.1, vB i t2.2.1, vB j t2.2.2} : Finset (Fin 21)) := by rw [← hTeq]; simp
              simp only [mem_insert, mem_singleton] at hmem
              rcases hmem with h | h | h
              · exact (hvB_ne_vU i _ _ h).elim
              · exact hne (Prod.ext hu (Prod.ext (hvB_inj i _ i _ h).2 hc2))
              · exact (hij (hvB_inj i _ j _ h).1).elim
          · rintro ⟨hc1, hc2⟩
            have hbi_ne_bj : vB i t1.2.1 ≠ vB j t1.2.2 := fun h => hij (hvB_inj i _ j _ h).1
            have hTeq : ({vU t1.1, vB i t1.2.1, vB j t1.2.2} : Finset (Fin 21)) = {vU t2.1, vB i t2.2.1, vB j t2.2.2} :=
              (hpt_uniq (vB i t1.2.1) (vB j t1.2.2) hbi_ne_bj _ h1.2 (by simp) (by simp)).trans
              (hpt_uniq (vB i t1.2.1) (vB j t1.2.2) hbi_ne_bj _ h2.2 (by rw [hc1]; simp) (by rw [hc2]; simp)).symm
            have hmem : vU t1.1 ∈ ({vU t2.1, vB i t2.2.1, vB j t2.2.2} : Finset (Fin 21)) := by rw [← hTeq]; simp
            simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with h | h | h
            · exact hne (Prod.ext (hvU_inj h) (Prod.ext hc1 hc2))
            · exact (hvB_ne_vU i _ _ h.symm).elim
            · exact (hvB_ne_vU j _ _ h.symm).elim
          · intro hu hc1 hc2
            have hd12 : Disjoint ({vU t1.1, vB i t1.2.1, vB j t1.2.2} : Finset (Fin 21)) {vU t2.1, vB i t2.2.1, vB j t2.2.2} := by
              rw [disjoint_left]; intro x hx1 hx2; simp only [mem_insert, mem_singleton] at hx1 hx2
              rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
              · exact hu (hvU_inj h)
              · exact hvB_ne_vU i _ _ h.symm
              · exact hvB_ne_vU j _ _ h.symm
              · exact hvB_ne_vU i _ _ h
              · exact hc1 (hvB_inj i _ i _ h).2
              · exact hij (hvB_inj i _ j _ h).1
              · exact hvB_ne_vU j _ _ h
              · exact hij.symm (hvB_inj j _ i _ h).1
              · exact hc2 (hvB_inj j _ j _ h).2
            constructor
            · intro e hbe; by_contra hno_hit; push Not at hno_hit
              obtain ⟨_, hme⟩ := (hcol_bit i (thirdCol t1.2.1 t2.2.1) e.1).mp hbe
              obtain ⟨p, hTp, _⟩ := hedgeT_third e
              have hp : vB0 p.1 p.2 = vB i (thirdCol t1.2.1 t2.2.1) := by
                rw [hTp] at hme; simp only [mem_insert, mem_singleton] at hme
                rcases hme with h | h | h; exact (hvB_ne_vU i _ _ h).elim; exact (hvB_ne_vU i _ _ h).elim; exact h.symm
              rw [hp] at hTp
              obtain ⟨_, hth1, hth2, _⟩ := thirdCol_spec hc1
              have hd1e : Disjoint ({vU t1.1, vB i t1.2.1, vB j t1.2.2} : Finset (Fin 21)) (edgeT e) := by
                rw [hTp, disjoint_left]; intro x hx1 hxe; simp only [mem_insert, mem_singleton] at hx1 hxe
                rcases hx1 with rfl | rfl | rfl <;> rcases hxe with h | h | h
                · exact hno_hit.1 (congrArg Fin.val (hvU_inj h.symm))
                · exact hno_hit.2.1 (congrArg Fin.val (hvU_inj h.symm))
                · exact hvB_ne_vU i _ _ h.symm
                · exact hvB_ne_vU i _ _ h
                · exact hvB_ne_vU i _ _ h
                · exact hth1 (hvB_inj i _ i _ h).2.symm
                · exact hvB_ne_vU j _ _ h
                · exact hvB_ne_vU j _ _ h
                · exact hij.symm (hvB_inj j _ i _ h).1
              have hd2e : Disjoint ({vU t2.1, vB i t2.2.1, vB j t2.2.2} : Finset (Fin 21)) (edgeT e) := by
                rw [hTp, disjoint_left]; intro x hx2 hxe; simp only [mem_insert, mem_singleton] at hx2 hxe
                rcases hx2 with rfl | rfl | rfl <;> rcases hxe with h | h | h
                · exact hno_hit.2.2.1 (congrArg Fin.val (hvU_inj h.symm))
                · exact hno_hit.2.2.2 (congrArg Fin.val (hvU_inj h.symm))
                · exact hvB_ne_vU i _ _ h.symm
                · exact hvB_ne_vU i _ _ h
                · exact hvB_ne_vU i _ _ h
                · exact hth2 (hvB_inj i _ i _ h).2.symm
                · exact hvB_ne_vU j _ _ h
                · exact hvB_ne_vU j _ _ h
                · exact hij.symm (hvB_inj j _ i _ h).1
              exact no_swap_2_to_3 (blk i) (hblk_M i) (blk j) (hblk_M j) (hblk_inj.ne hij)
                _ h1.2 _ h2.2 (edgeT e) (hedgeT_spec e).1 hd12 hd1e hd2e
                (hdisj_t1_other t1.1 t1.2.1 t1.2.2) (hdisj_t1_other t2.1 t2.2.1 t2.2.2)
                (fun A hAM hni _ => hdisj_edge_other i (thirdCol t1.2.1 t2.2.1) e hme A hAM hni)
            · intro e hbe; by_contra hno_hit; push Not at hno_hit
              obtain ⟨_, hme⟩ := (hcol_bit j (thirdCol t1.2.2 t2.2.2) e.1).mp hbe
              obtain ⟨p, hTp, _⟩ := hedgeT_third e
              have hp : vB0 p.1 p.2 = vB j (thirdCol t1.2.2 t2.2.2) := by
                rw [hTp] at hme; simp only [mem_insert, mem_singleton] at hme
                rcases hme with h | h | h; exact (hvB_ne_vU j _ _ h).elim; exact (hvB_ne_vU j _ _ h).elim; exact h.symm
              rw [hp] at hTp
              obtain ⟨_, hth1, hth2, _⟩ := thirdCol_spec hc2
              have hd1e : Disjoint ({vU t1.1, vB i t1.2.1, vB j t1.2.2} : Finset (Fin 21)) (edgeT e) := by
                rw [hTp, disjoint_left]; intro x hx1 hxe; simp only [mem_insert, mem_singleton] at hx1 hxe
                rcases hx1 with rfl | rfl | rfl <;> rcases hxe with h | h | h
                · exact hno_hit.1 (congrArg Fin.val (hvU_inj h.symm))
                · exact hno_hit.2.1 (congrArg Fin.val (hvU_inj h.symm))
                · exact hvB_ne_vU j _ _ h.symm
                · exact hvB_ne_vU i _ _ h
                · exact hvB_ne_vU i _ _ h
                · exact hij (hvB_inj i _ j _ h).1
                · exact hvB_ne_vU j _ _ h
                · exact hvB_ne_vU j _ _ h
                · exact hth1 (hvB_inj j _ j _ h).2.symm
              have hd2e : Disjoint ({vU t2.1, vB i t2.2.1, vB j t2.2.2} : Finset (Fin 21)) (edgeT e) := by
                rw [hTp, disjoint_left]; intro x hx2 hxe; simp only [mem_insert, mem_singleton] at hx2 hxe
                rcases hx2 with rfl | rfl | rfl <;> rcases hxe with h | h | h
                · exact hno_hit.2.2.1 (congrArg Fin.val (hvU_inj h.symm))
                · exact hno_hit.2.2.2 (congrArg Fin.val (hvU_inj h.symm))
                · exact hvB_ne_vU j _ _ h.symm
                · exact hvB_ne_vU i _ _ h
                · exact hvB_ne_vU i _ _ h
                · exact hij (hvB_inj i _ j _ h).1
                · exact hvB_ne_vU j _ _ h
                · exact hvB_ne_vU j _ _ h
                · exact hth2 (hvB_inj j _ j _ h).2.symm
              exact no_swap_2_to_3 (blk i) (hblk_M i) (blk j) (hblk_M j) (hblk_inj.ne hij)
                _ h1.2 _ h2.2 (edgeT e) (hedgeT_spec e).1 hd12 hd1e hd2e
                (hdisj_t1_other t1.1 t1.2.1 t1.2.2) (hdisj_t1_other t2.1 t2.2.1 t2.2.2)
                (fun A hAM _ hnj => hdisj_edge_other j (thirdCol t1.2.2 t2.2.2) e hme A hAM hnj)
      hpm_exist := hpm_exist
      hpm_none := hpm_none }
  exact cfg.absurd

end E19N21STS21

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun _K unif linear h70 =>
    E19N21STS21.exists_m6_sts21 unif linear h70
      (E19N21K68.exists_m5_n21_ge61 unif linear (by omega))
