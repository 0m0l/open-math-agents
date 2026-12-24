import OMAStatements.S_g_pmms_approximation_constant

/-!
The universal PMMS constant is at most 26/27, which is less than (√79 - 5)/4.

The instance has 4 agents and 13 goods of four kinds: 3 goods A, 3 goods B, 6 goods C and 1 good D.
Agents 0 and 1 value the kinds A, B, C, D at 8, 3, 9, 3; agents 2 and 3 value them at 3, 8, 9, 3.
In every complete allocation some agent i has, for some other agent j, a bundle worth at most 26/27 of
her maximin share of the two bundles together.  Only the numbers of goods of each kind matter, and
the kernel checks all of them (`chk_true`).
-/

namespace OMA.PmmsProof

open OMA.S_g_pmms_approximation_constant

/-- The shares for `p`, `q`, `r` goods of value 8, 3, 9, packed in 6 bits each. -/
def tab : ℕ := 5227620535166253666403051157039390884888693212056997497446114410407200623307319867398088589264097031246536781177352610140991393360112739078346135574994405352618591478028641961121104407047653435083910999245582301419898277231772640517789923345500492566528

def sh (p q r : ℕ) : ℕ := (tab >>> (6 * (35 * p + 7 * q + r))) % 64

theorem sh_spec : ∀ p < 4, ∀ q < 5, ∀ r < 7, ∃ p' ≤ p, ∃ q' ≤ q, ∃ r' ≤ r,
    sh p q r ≤ 8 * p' + 3 * q' + 9 * r' ∧
    sh p q r ≤ 8 * (p - p') + 3 * (q - q') + 9 * (r - r') := by
  decide +kernel

/-- An agent with `p`, `q`, `r` goods of value 8, 3, 9 against one with `p'`, `q'`, `r'` such goods. -/
def bad (p q r p' q' r' : ℕ) : Bool :=
  Nat.ble 1 (sh (p + p') (q + q') (r + r')) &&
    Nat.ble (27 * (8 * p + 3 * q + 9 * r)) (26 * sh (p + p') (q + q') (r + r'))

def bad0 (a b c d a' b' c' d' : ℕ) : Bool := bad a (b + d) c a' (b' + d') c'

def bad1 (a b c d a' b' c' d' : ℕ) : Bool := bad b (a + d) c b' (a' + d') c'

def chk3 (a0 b0 c0 d0 a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : ℕ) : Bool :=
  bad0 a0 b0 c0 d0 a2 b2 c2 d2 || (bad1 a2 b2 c2 d2 a0 b0 c0 d0 ||
  (bad0 a1 b1 c1 d1 a2 b2 c2 d2 || (bad1 a2 b2 c2 d2 a1 b1 c1 d1 ||
  (bad0 a0 b0 c0 d0 a3 b3 c3 d3 || (bad1 a3 b3 c3 d3 a0 b0 c0 d0 ||
  (bad0 a1 b1 c1 d1 a3 b3 c3 d3 || (bad1 a3 b3 c3 d3 a1 b1 c1 d1 ||
  (bad1 a2 b2 c2 d2 a3 b3 c3 d3 || bad1 a3 b3 c3 d3 a2 b2 c2 d2))))))))

def chk2 (a0 b0 c0 d0 a1 b1 c1 d1 : ℕ) : Bool :=
  bad0 a0 b0 c0 d0 a1 b1 c1 d1 || (bad0 a1 b1 c1 d1 a0 b0 c0 d0 ||
  (List.range (4 - a0 - a1)).all fun a2 => (List.range (4 - b0 - b1)).all fun b2 =>
  (List.range (7 - c0 - c1)).all fun c2 => (List.range (2 - d0 - d1)).all fun d2 =>
    chk3 a0 b0 c0 d0 a1 b1 c1 d1 a2 b2 c2 d2
      (3 - a0 - a1 - a2) (3 - b0 - b1 - b2) (6 - c0 - c1 - c2) (1 - d0 - d1 - d2))

def chk : Bool :=
  (List.range 4).all fun a0 => (List.range 4).all fun b0 =>
  (List.range 7).all fun c0 => (List.range 2).all fun d0 =>
  (List.range (4 - a0)).all fun a1 => (List.range (4 - b0)).all fun b1 =>
  (List.range (7 - c0)).all fun c1 => (List.range (2 - d0)).all fun d1 =>
    chk2 a0 b0 c0 d0 a1 b1 c1 d1

theorem chk_true : chk = true := by decide +kernel

/-- The value of a good in class 0, 1, 2. -/
def cv (x : Fin 3) : ℕ := if x = 0 then 8 else if x = 1 then 3 else 9

theorem val_eq (cl : Fin 13 → Fin 3) (S : Finset (Fin 13)) :
    ∑ g ∈ S, cv (cl g) = 8 * (S.filter fun g => cl g = 0).card +
      3 * (S.filter fun g => cl g = 1).card + 9 * (S.filter fun g => cl g = 2).card := by
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  generalize cl g = x
  revert x
  decide

theorem split (cl : Fin 13 → Fin 3) (U : Finset (Fin 13)) {p q r : ℕ}
    (hp : p ≤ (U.filter fun g => cl g = 0).card) (hq : q ≤ (U.filter fun g => cl g = 1).card)
    (hr : r ≤ (U.filter fun g => cl g = 2).card) :
    ∃ T ⊆ U, ∑ g ∈ T, cv (cl g) = 8 * p + 3 * q + 9 * r := by
  obtain ⟨A, hA, rfl⟩ := Finset.exists_subset_card_eq hp
  obtain ⟨B, hB, rfl⟩ := Finset.exists_subset_card_eq hq
  obtain ⟨C, hC, rfl⟩ := Finset.exists_subset_card_eq hr
  have hA' : ∀ g ∈ A, g ∈ U ∧ cl g = 0 := fun g hg => Finset.mem_filter.1 (hA hg)
  have hB' : ∀ g ∈ B, g ∈ U ∧ cl g = 1 := fun g hg => Finset.mem_filter.1 (hB hg)
  have hC' : ∀ g ∈ C, g ∈ U ∧ cl g = 2 := fun g hg => Finset.mem_filter.1 (hC hg)
  have h1 : Disjoint A B := Finset.disjoint_left.2 fun g h h' => by
    have := (hA' g h).2.symm.trans (hB' g h').2
    exact absurd this (by decide)
  have h2 : Disjoint (A ∪ B) C := Finset.disjoint_left.2 fun g h h' => by
    rcases Finset.mem_union.1 h with h | h
    · exact absurd ((hA' g h).2.symm.trans (hC' g h').2) (by decide)
    · exact absurd ((hB' g h).2.symm.trans (hC' g h').2) (by decide)
  refine ⟨A ∪ B ∪ C, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact (hA' g h).1
      · exact (hB' g h).1
    · exact (hC' g h).1
  · rw [Finset.sum_union h2, Finset.sum_union h1,
      Finset.sum_congr rfl fun g hg => congrArg cv (hA' g hg).2,
      Finset.sum_congr rfl fun g hg => congrArg cv (hB' g hg).2,
      Finset.sum_congr rfl fun g hg => congrArg cv (hC' g hg).2]
    simp only [Finset.sum_const, smul_eq_mul]
    have e0 : cv 0 = 8 := rfl
    have e1 : cv 1 = 3 := rfl
    have e2 : cv 2 = 9 := rfl
    rw [e0, e1, e2]
    ring

theorem share_ge (cl : Fin 13 → Fin 3) (U : Finset (Fin 13))
    (hp : (U.filter fun g => cl g = 0).card < 4) (hq : (U.filter fun g => cl g = 1).card < 5)
    (hr : (U.filter fun g => cl g = 2).card < 7) :
    ((sh (U.filter fun g => cl g = 0).card (U.filter fun g => cl g = 1).card
      (U.filter fun g => cl g = 2).card : ℕ) : ℝ) ≤ pairShare (fun g => ((cv (cl g) : ℕ) : ℝ)) U := by
  obtain ⟨p, hp', q, hq', r, hr', h1, h2⟩ := sh_spec _ hp _ hq _ hr
  obtain ⟨T, hT, hv⟩ := split cl U hp' hq' hr'
  have hs := Finset.sum_sdiff (f := fun g => cv (cl g)) hT
  have hU := val_eq cl U
  unfold pairShare
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_powerset.2 hT))
  refine le_min ?_ ?_
  · rw [← Nat.cast_sum]
    exact_mod_cast hv ▸ h1
  · rw [← Nat.cast_sum]
    have : sh (U.filter fun g => cl g = 0).card (U.filter fun g => cl g = 1).card
        (U.filter fun g => cl g = 2).card ≤ ∑ g ∈ U \ T, cv (cl g) := by omega
    exact_mod_cast this

/-- The kind of a good: A = 0, B = 1, C = 2, D = 3. -/
def kd (g : Fin 13) : Fin 4 := if g.val < 3 then 0 else if g.val < 6 then 1 else if g.val < 12 then 2 else 3

/-- Value classes of the kinds for agents 0, 1 and for agents 2, 3. -/
def k0 (x : Fin 4) : Fin 3 := if x = 0 then 0 else if x = 2 then 2 else 1

def k1 (x : Fin 4) : Fin 3 := if x = 1 then 0 else if x = 2 then 2 else 1

def c0 (g : Fin 13) : Fin 3 := k0 (kd g)

def c1 (g : Fin 13) : Fin 3 := k1 (kd g)

def cls (i : Fin 4) : Fin 13 → Fin 3 := if i.val < 2 then c0 else c1

/-- The number of goods of kind `k` in `S`. -/
def ct (S : Finset (Fin 13)) (k : Fin 4) : ℕ := (S.filter fun g => kd g = k).card

theorem k0_all : ∀ x : Fin 4, ((if k0 x = 0 then 1 else 0) = if x = 0 then 1 else 0) ∧
    ((if k0 x = 1 then 1 else 0) = (if x = 1 then 1 else 0) + if x = 3 then 1 else 0) ∧
    ((if k0 x = 2 then 1 else 0) = if x = 2 then 1 else 0) := by decide

theorem k1_all : ∀ x : Fin 4, ((if k1 x = 0 then 1 else 0) = if x = 1 then 1 else 0) ∧
    ((if k1 x = 1 then 1 else 0) = (if x = 0 then 1 else 0) + if x = 3 then 1 else 0) ∧
    ((if k1 x = 2 then 1 else 0) = if x = 2 then 1 else 0) := by decide

theorem c0_ct (S : Finset (Fin 13)) : (S.filter fun g => c0 g = 0).card = ct S 0 ∧
    (S.filter fun g => c0 g = 1).card = ct S 1 + ct S 3 ∧
    (S.filter fun g => c0 g = 2).card = ct S 2 := by
  unfold ct
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_filter, Finset.card_filter]
    exact Finset.sum_congr rfl fun g _ => (k0_all (kd g)).1
  · rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => (k0_all (kd g)).2.1
  · rw [Finset.card_filter, Finset.card_filter]
    exact Finset.sum_congr rfl fun g _ => (k0_all (kd g)).2.2

theorem c1_ct (S : Finset (Fin 13)) : (S.filter fun g => c1 g = 0).card = ct S 1 ∧
    (S.filter fun g => c1 g = 1).card = ct S 0 + ct S 3 ∧
    (S.filter fun g => c1 g = 2).card = ct S 2 := by
  unfold ct
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_filter, Finset.card_filter]
    exact Finset.sum_congr rfl fun g _ => (k1_all (kd g)).1
  · rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => (k1_all (kd g)).2.1
  · rw [Finset.card_filter, Finset.card_filter]
    exact Finset.sum_congr rfl fun g _ => (k1_all (kd g)).2.2

theorem ct_union {S T : Finset (Fin 13)} (h : Disjoint S T) (k : Fin 4) :
    ct (S ∪ T) k = ct S k + ct T k := by
  unfold ct
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem bundle_disj (a : Fin 13 → Fin 4) {i j : Fin 4} (h : i ≠ j) :
    Disjoint (bundle a i) (bundle a j) := by
  refine Finset.disjoint_left.2 fun g hi hj => h ?_
  exact (Finset.mem_filter.1 hi).2.symm.trans (Finset.mem_filter.1 hj).2

theorem ct_univ : ct Finset.univ 0 = 3 ∧ ct Finset.univ 1 = 3 ∧ ct Finset.univ 2 = 6 ∧
    ct Finset.univ 3 = 1 := by decide

theorem fin4_sum : ∀ x : Fin 4, 1 = (if x = 0 then 1 else 0) + (if x = 1 then 1 else 0) +
    (if x = 2 then 1 else 0) + (if x = 3 then 1 else 0) := by decide

theorem ct_total (a : Fin 13 → Fin 4) (k : Fin 4) : ct Finset.univ k =
    ct (bundle a 0) k + ct (bundle a 1) k + ct (bundle a 2) k + ct (bundle a 3) k := by
  have e : ∀ i : Fin 4, ct (bundle a i) k =
      ∑ g ∈ Finset.univ.filter (fun g => kd g = k), if a g = i then 1 else 0 := by
    intro i
    unfold ct bundle
    rw [Finset.filter_filter, ← Finset.card_filter, Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr fun g _ => and_comm)
  rw [e, e, e, e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold ct
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun g _ => fin4_sum (a g)

/-- The valuations of the four agents. -/
noncomputable def vv (i : Fin 4) (g : Fin 13) : ℝ := ((cv (cls i g) : ℕ) : ℝ)

/-- Agent `i` has at most 26/27 of a positive pairwise share against agent `j`. -/
def Fails (a : Fin 13 → Fin 4) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ ∃ s : ℕ, 1 ≤ s ∧
    (s : ℝ) ≤ pairShare (vv i) (bundle a i ∪ bundle a j) ∧
    27 * ∑ g ∈ bundle a i, vv i g ≤ 26 * (s : ℝ)

theorem fails_of (a : Fin 13 → Fin 4) (i j : Fin 4) (hij : i ≠ j) (cl : Fin 13 → Fin 3)
    (hcl : cls i = cl) {p q r p' q' r' : ℕ}
    (e0 : ((bundle a i).filter fun g => cl g = 0).card = p)
    (e1 : ((bundle a i).filter fun g => cl g = 1).card = q)
    (e2 : ((bundle a i).filter fun g => cl g = 2).card = r)
    (f0 : ((bundle a j).filter fun g => cl g = 0).card = p')
    (f1 : ((bundle a j).filter fun g => cl g = 1).card = q')
    (f2 : ((bundle a j).filter fun g => cl g = 2).card = r')
    (hp : p + p' < 4) (hq : q + q' < 5) (hr : r + r' < 7)
    (h : bad p q r p' q' r' = true) : Fails a := by
  have hd := bundle_disj a hij
  have u : ∀ x : Fin 3, ((bundle a i ∪ bundle a j).filter fun g => cl g = x).card =
      ((bundle a i).filter fun g => cl g = x).card + ((bundle a j).filter fun g => cl g = x).card := by
    intro x
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
  have hb : 1 ≤ sh (p + p') (q + q') (r + r') ∧
      27 * (8 * p + 3 * q + 9 * r) ≤ 26 * sh (p + p') (q + q') (r + r') := by
    unfold bad at h
    rw [Bool.and_eq_true] at h
    exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
  have hs := share_ge cl (bundle a i ∪ bundle a j) (by rw [u, e0, f0]; exact hp)
    (by rw [u, e1, f1]; exact hq) (by rw [u, e2, f2]; exact hr)
  rw [u, u, u, e0, e1, e2, f0, f1, f2] at hs
  have hv := val_eq cl (bundle a i)
  rw [e0, e1, e2] at hv
  refine ⟨i, j, hij, _, hb.1, ?_, ?_⟩
  · have : vv i = fun g => ((cv (cl g) : ℕ) : ℝ) := by funext g; unfold vv; rw [hcl]
    rw [this]
    exact hs
  · unfold vv
    rw [hcl, ← Nat.cast_sum, hv]
    exact_mod_cast hb.2

theorem fails (a : Fin 13 → Fin 4) : Fails a := by
  obtain ⟨u0, u1, u2, u3⟩ := ct_univ
  have t0 := (ct_total a 0).symm.trans u0
  have t1 := (ct_total a 1).symm.trans u1
  have t2 := (ct_total a 2).symm.trans u2
  have t3 := (ct_total a 3).symm.trans u3
  have P0 : ∀ i j : Fin 4, i ≠ j → cls i = c0 →
      ct (bundle a i) 0 + ct (bundle a j) 0 < 4 →
      (ct (bundle a i) 1 + ct (bundle a i) 3) + (ct (bundle a j) 1 + ct (bundle a j) 3) < 5 →
      ct (bundle a i) 2 + ct (bundle a j) 2 < 7 →
      bad0 (ct (bundle a i) 0) (ct (bundle a i) 1) (ct (bundle a i) 2) (ct (bundle a i) 3)
        (ct (bundle a j) 0) (ct (bundle a j) 1) (ct (bundle a j) 2) (ct (bundle a j) 3) = true →
      Fails a := by
    intro i j hij hc h1 h2 h3 h
    exact fails_of a i j hij c0 hc (c0_ct _).1 (c0_ct _).2.1 (c0_ct _).2.2 (c0_ct _).1 (c0_ct _).2.1
      (c0_ct _).2.2 h1 h2 h3 h
  have P1 : ∀ i j : Fin 4, i ≠ j → cls i = c1 →
      ct (bundle a i) 1 + ct (bundle a j) 1 < 4 →
      (ct (bundle a i) 0 + ct (bundle a i) 3) + (ct (bundle a j) 0 + ct (bundle a j) 3) < 5 →
      ct (bundle a i) 2 + ct (bundle a j) 2 < 7 →
      bad1 (ct (bundle a i) 0) (ct (bundle a i) 1) (ct (bundle a i) 2) (ct (bundle a i) 3)
        (ct (bundle a j) 0) (ct (bundle a j) 1) (ct (bundle a j) 2) (ct (bundle a j) 3) = true →
      Fails a := by
    intro i j hij hc h1 h2 h3 h
    exact fails_of a i j hij c1 hc (c1_ct _).1 (c1_ct _).2.1 (c1_ct _).2.2 (c1_ct _).1 (c1_ct _).2.1
      (c1_ct _).2.2 h1 h2 h3 h
  have p01 := P0 0 1 (by decide) rfl
  have p10 := P0 1 0 (by decide) rfl
  have p02 := P0 0 2 (by decide) rfl
  have p20 := P1 2 0 (by decide) rfl
  have p12 := P0 1 2 (by decide) rfl
  have p21 := P1 2 1 (by decide) rfl
  have p03 := P0 0 3 (by decide) rfl
  have p30 := P1 3 0 (by decide) rfl
  have p13 := P0 1 3 (by decide) rfl
  have p31 := P1 3 1 (by decide) rfl
  have p23 := P1 2 3 (by decide) rfl
  have p32 := P1 3 2 (by decide) rfl
  clear P0 P1
  generalize ct (bundle a 0) 0 = a0 at *
  generalize ct (bundle a 0) 1 = b0 at *
  generalize ct (bundle a 0) 2 = c0 at *
  generalize ct (bundle a 0) 3 = d0 at *
  generalize ct (bundle a 1) 0 = a1 at *
  generalize ct (bundle a 1) 1 = b1 at *
  generalize ct (bundle a 1) 2 = c1 at *
  generalize ct (bundle a 1) 3 = d1 at *
  generalize ct (bundle a 2) 0 = a2 at *
  generalize ct (bundle a 2) 1 = b2 at *
  generalize ct (bundle a 2) 2 = c2 at *
  generalize ct (bundle a 2) 3 = d2 at *
  generalize ct (bundle a 3) 0 = a3 at *
  generalize ct (bundle a 3) 1 = b3 at *
  generalize ct (bundle a 3) 2 = c3 at *
  generalize ct (bundle a 3) 3 = d3 at *
  have h := chk_true
  unfold chk at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h := h a0 (by omega) b0 (by omega) c0 (by omega) d0 (by omega) a1 (by omega) b1 (by omega)
    c1 (by omega) d1 (by omega)
  unfold chk2 at h
  simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range] at h
  rcases h with h | h | h
  · exact p01 (by omega) (by omega) (by omega) h
  · exact p10 (by omega) (by omega) (by omega) h
  · have h := h a2 (by omega) b2 (by omega) c2 (by omega) d2 (by omega)
    rw [show 3 - a0 - a1 - a2 = a3 by omega, show 3 - b0 - b1 - b2 = b3 by omega,
      show 6 - c0 - c1 - c2 = c3 by omega, show 1 - d0 - d1 - d2 = d3 by omega] at h
    unfold chk3 at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h | h | h | h | h | h | h | h | h
    · exact p02 (by omega) (by omega) (by omega) h
    · exact p20 (by omega) (by omega) (by omega) h
    · exact p12 (by omega) (by omega) (by omega) h
    · exact p21 (by omega) (by omega) (by omega) h
    · exact p03 (by omega) (by omega) (by omega) h
    · exact p30 (by omega) (by omega) (by omega) h
    · exact p13 (by omega) (by omega) (by omega) h
    · exact p31 (by omega) (by omega) (by omega) h
    · exact p23 (by omega) (by omega) (by omega) h
    · exact p32 (by omega) (by omega) (by omega) h

theorem le_of_guaranteed {α : ℝ} (h : Guaranteed α) : α ≤ 26 / 27 := by
  obtain ⟨a, ha⟩ := h 4 13 vv (by norm_num) fun i g => Nat.cast_nonneg _
  obtain ⟨i, j, hij, s, hs, h1, h2⟩ := fails a
  have h3 := ha i j hij
  have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  by_contra hα
  have hα' : 26 / 27 < α := not_le.1 hα
  have h4 : 26 / 27 * pairShare (vv i) (bundle a i ∪ bundle a j) <
      α * pairShare (vv i) (bundle a i ∪ bundle a j) :=
    mul_lt_mul_of_pos_right hα' (by linarith)
  linarith

theorem guaranteed_zero : Guaranteed 0 := fun n m v hn hv => ⟨fun _ => ⟨0, hn⟩, fun i j _ => by
  rw [zero_mul]
  exact Finset.sum_nonneg fun g _ => hv i g⟩

theorem alpha_le : alphaPMMS ≤ 26 / 27 :=
  csSup_le ⟨0, guaranteed_zero⟩ fun _ h => le_of_guaranteed h

end OMA.PmmsProof

theorem OMA.solution : type_of% @OMA.S_g_pmms_approximation_constant.main := by
  have h1 : (8.86 : ℝ) < Real.sqrt 79 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 := OMA.PmmsProof.alpha_le
  change OMA.S_g_pmms_approximation_constant.alphaPMMS < (Real.sqrt 79 - 5) / 4
  linarith
