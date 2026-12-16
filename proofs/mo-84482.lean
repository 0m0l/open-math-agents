import OMAStatements.S_mo_84482

/-!
# Proof of MO-84482: Maximal Tori and Group Structures on Spheres
-/

namespace OMA.P_mo_84482

open OMA.S_mo_84482

/-! ## Part 1: Hopf's Cohomological Rank-1 Criterion -/

private theorem extBetti_zero_pos (degs : List Nat) :
    extBetti degs 0 ≥ 1 := by
  induction degs with
  | nil => simp [extBetti]
  | cons d ds ih =>
    simp only [extBetti]
    omega

private theorem extBetti_mem_pos (d : Nat) (ds : List Nat) :
    extBetti (d :: ds) d ≥ 1 := by
  simp only [extBetti, Nat.le_refl, ↓reduceIte, Nat.sub_self]
  have h0 := extBetti_zero_pos ds
  omega

private theorem extBetti_sum_two_pos (d1 d2 : Nat) (ds : List Nat) :
    extBetti (d1 :: d2 :: ds) (d1 + d2) ≥ 1 := by
  rw [extBetti]
  have hle1 : d1 ≤ d1 + d2 := Nat.le_add_right d1 d2
  have hsub : d1 + d2 - d1 = d2 := Nat.add_sub_cancel_left d1 d2
  rw [if_pos hle1, hsub]
  have h2 := extBetti_mem_pos d2 ds
  omega

private theorem sphereBetti_pos_eq (n k : Nat) (hk : k ≥ 1) (h : sphereBetti n k ≥ 1) :
    k = n := by
  unfold sphereBetti at h
  have hk0 : k ≠ 0 := by omega
  rw [if_neg hk0] at h
  by_cases hkn : k = n
  · exact hkn
  · rw [if_neg hkn] at h
    omega

private theorem part1_hopf_rank_one :
    ∀ (n : Nat) (degs : List Nat),
      n ≥ 1 →
      (∀ d ∈ degs, d % 2 = 1) →
      (∀ k : Nat, extBetti degs k = sphereBetti n k) →
      n % 2 = 1 ∧ degs.length = 1 ∧ degs = [n] := by
  intro n degs hn hodd hbetti
  cases degs with
  | nil =>
    have h := hbetti n
    unfold extBetti sphereBetti at h
    have hn0 : n ≠ 0 := by omega
    rw [if_neg hn0, if_pos rfl] at h
    omega
  | cons d1 rest =>
    cases rest with
    | nil =>
      have hd1_odd : d1 % 2 = 1 := hodd d1 (List.Mem.head [])
      have hd1_pos : d1 ≥ 1 := by omega
      have h1 : extBetti [d1] d1 ≥ 1 := extBetti_mem_pos d1 []
      rw [hbetti d1] at h1
      have hdn : d1 = n := sphereBetti_pos_eq n d1 hd1_pos h1
      subst hdn
      exact ⟨hd1_odd, rfl, rfl⟩
    | cons d2 ds =>
      have hd1_odd : d1 % 2 = 1 := hodd d1 (List.Mem.head (d2 :: ds))
      have hd2_odd : d2 % 2 = 1 := hodd d2 (List.Mem.tail d1 (List.Mem.head ds))
      have hd1_pos : d1 ≥ 1 := by omega
      have hd2_pos : d2 ≥ 1 := by omega
      have h1 : extBetti (d1 :: d2 :: ds) d1 ≥ 1 := extBetti_mem_pos d1 (d2 :: ds)
      have h12 : extBetti (d1 :: d2 :: ds) (d1 + d2) ≥ 1 := extBetti_sum_two_pos d1 d2 ds
      rw [hbetti d1] at h1
      rw [hbetti (d1 + d2)] at h12
      have eq1 : d1 = n := sphereBetti_pos_eq n d1 hd1_pos h1
      have eq2 : d1 + d2 = n := sphereBetti_pos_eq n (d1 + d2) (by omega) h12
      omega

/-! ## Part 2: Rank-1 Reduced Root System Classification -/

private theorem int_mul_eq_four (m n : Int) (h : m * n = 4) :
    m = 1 ∨ m = -1 ∨ m = 2 ∨ m = -2 ∨ m = 4 ∨ m = -4 := by
  have habs : m.natAbs * n.natAbs = 4 := by
    have h1 : (m * n).natAbs = 4 := by rw [h]; decide
    rwa [Int.natAbs_mul] at h1
  have hle : m.natAbs ≤ 4 := by
    cases hn : n.natAbs with
    | zero => rw [hn, Nat.mul_zero] at habs; omega
    | succ k =>
      rw [hn] at habs
      have : m.natAbs * 1 ≤ m.natAbs * (k + 1) := Nat.mul_le_mul_left m.natAbs (by omega)
      omega
  have hcases : m.natAbs = 1 ∨ m.natAbs = 2 ∨ m.natAbs = 4 := by
    have h0 : m.natAbs ≠ 0 := by
      intro hz; rw [hz, Nat.zero_mul] at habs; omega
    have h3 : m.natAbs ≠ 3 := by
      intro h3; rw [h3] at habs; omega
    omega
  rcases hcases with h1 | h2 | h4
  · rcases Int.natAbs_eq m with hm | hm
    · left; omega
    · right; left; omega
  · rcases Int.natAbs_eq m with hm | hm
    · right; right; left; omega
    · right; right; right; left; omega
  · rcases Int.natAbs_eq m with hm | hm
    · right; right; right; right; left; omega
    · right; right; right; right; right; omega

private theorem rat_intCast_inj (a b : Int) (h : (a : Rat) = (b : Rat)) : a = b := by
  exact congrArg Rat.num h

private theorem part2_root_system_1d :
    ∀ roots : List Rat, IsReducedRootSystem1D roots →
      roots.length = 0 ∨ roots.length = 2 := by
  intro roots hR
  rcases hR with ⟨hnodup, hne0, hneg, hcryst, hred⟩
  cases roots with
  | nil => exact Or.inl rfl
  | cons α rest =>
    right
    have hα_mem : α ∈ α :: rest := List.Mem.head rest
    have hα_ne : α ≠ 0 := hne0 α hα_mem
    have hnegα_mem : -α ∈ α :: rest := hneg α hα_mem
    have hβ_eq : ∀ β ∈ α :: rest, β = α ∨ β = -α := by
      intro β hβ_mem
      have hβ_ne : β ≠ 0 := hne0 β hβ_mem
      rcases hcryst α hα_mem β hβ_mem with ⟨m, hm⟩
      rcases hcryst β hβ_mem α hα_mem with ⟨n, hn⟩
      have hprod : ((m * n : Int) : Rat) * (α * β) = ((4 : Int) : Rat) * (α * β) := by
        have h1 : ((m : Rat) * α) * ((n : Rat) * β) = ((2 : Rat) * β) * ((2 : Rat) * α) := by
          rw [← hm, ← hn]
        grind
      have hαβ_ne : α * β ≠ 0 := by grind
      have hmn_rat : ((m * n : Int) : Rat) = ((4 : Int) : Rat) := by grind
      have hmn : m * n = 4 := rat_intCast_inj (m * n) 4 hmn_rat
      rcases int_mul_eq_four m n hmn with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso
        have h2β : (2 : Rat) * β = α := by grind
        exact hred β hβ_mem (h2β ▸ hα_mem)
      · exfalso
        have h2nβ : (2 : Rat) * (-β) = α := by grind
        exact hred (-β) (hneg β hβ_mem) (h2nβ ▸ hα_mem)
      · left; grind
      · right; grind
      · exfalso
        have h2α : (2 : Rat) * α = β := by grind
        exact hred α hα_mem (h2α ▸ hβ_mem)
      · exfalso
        have h2α : (2 : Rat) * α = -β := by grind
        exact hred α hα_mem (h2α ▸ hneg β hβ_mem)
    have hα_notin : α ∉ rest := (List.nodup_cons.mp hnodup).1
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hnegα_ne : -α ≠ α := by grind
    have hnegα_rest : -α ∈ rest := by
      rcases List.mem_cons.mp hnegα_mem with h | h
      · exact False.elim (hnegα_ne h)
      · exact h
    have hrest_all : ∀ β ∈ rest, β = -α := by
      intro β hβ
      rcases hβ_eq β (List.Mem.tail α hβ) with rfl | rfl
      · exact False.elim (hα_notin hβ)
      · rfl
    cases rest with
    | nil => cases hnegα_rest
    | cons γ tail =>
      have hγ_eq : γ = -α := hrest_all γ (List.Mem.head tail)
      subst hγ_eq
      cases tail with
      | nil => rfl
      | cons δ tail2 =>
        have hδ_eq : δ = -α := hrest_all δ (List.Mem.tail (-α) (List.Mem.head tail2))
        subst hδ_eq
        have hdup : (-α) ∉ (-α) :: tail2 := (List.nodup_cons.mp hrest_nodup).1
        exact False.elim (hdup (List.Mem.head tail2))

private theorem part2_empty_root_system : IsReducedRootSystem1D [] := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_, ?_⟩ <;> intro α h <;> cases h

private theorem part2_A1_root_system : IsReducedRootSystem1D [1, -1] := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro α h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · intro α h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  · intro α hα β hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hα hβ
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · exact ⟨2, by grind⟩
    · exact ⟨-2, by grind⟩
    · exact ⟨-2, by grind⟩
    · exact ⟨2, by grind⟩
  · intro α h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> (simp only [List.mem_cons, List.not_mem_nil, or_false]; grind)

/-! ## Part 3: Combined Dimension Rigidity (`n ∈ {1, 3}`) -/

private theorem part3_dim_rigidity :
    ∀ (n : Nat) (degs : List Nat) (roots : List Rat),
      n ≥ 1 →
      (∀ d ∈ degs, d % 2 = 1) →
      (∀ k : Nat, extBetti degs k = sphereBetti n k) →
      IsReducedRootSystem1D roots →
      n = degs.length + roots.length →
      n = 1 ∨ n = 3 := by
  intro n degs roots hn hodd hbetti hroot hdim
  have h1 := part1_hopf_rank_one n degs hn hodd hbetti
  have h2 := part2_root_system_1d roots hroot
  omega

/-! ## Part 4: Commutative Group Structure on `S¹(ℚ)` -/

private theorem part4_S1_group :
    onS1 cOne ∧
    (∀ x y, onS1 x → onS1 y → onS1 (cMul x y)) ∧
    (∀ x, onS1 x → onS1 (cConj x)) ∧
    (∀ x y z, cMul (cMul x y) z = cMul x (cMul y z)) ∧
    (∀ x, cMul cOne x = x ∧ cMul x cOne = x) ∧
    (∀ x, onS1 x → cMul x (cConj x) = cOne ∧ cMul (cConj x) x = cOne) ∧
    (∀ x y, cMul x y = cMul y x) ∧
    (∃ g, onS1 g ∧ g ≠ cOne) := by
  refine ⟨by unfold onS1 cOne; grind, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨x1, x2⟩ ⟨y1, y2⟩ hx hy
    unfold onS1 cMul at *
    grind
  · intro ⟨x1, x2⟩ hx
    unfold onS1 cConj at *
    grind
  · intro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩
    unfold cMul
    grind
  · intro ⟨x1, x2⟩
    unfold cMul cOne
    constructor <;> grind
  · intro ⟨x1, x2⟩ hx
    unfold onS1 cMul cConj cOne at *
    constructor <;> grind
  · intro ⟨x1, x2⟩ ⟨y1, y2⟩
    unfold cMul
    grind
  · exact ⟨(0, 1), by unfold onS1; grind, by unfold cOne; intro h; have := congrArg Prod.fst h; grind⟩

/-! ## Part 5: Non-Commutative Group Structure on `S³(ℚ)` -/

private theorem quat_ext {x y : Quat}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only at ha hb hc hd; subst ha; subst hb; subst hc; subst hd; rfl

private theorem qNormSq_mul (x y : Quat) :
    qNormSq (qMul x y) = qNormSq x * qNormSq y := by
  cases x; cases y
  unfold qNormSq qMul
  grind

private theorem qNormSq_conj (x : Quat) :
    qNormSq (qConj x) = qNormSq x := by
  cases x
  unfold qNormSq qConj
  grind

private theorem qMul_assoc (x y z : Quat) :
    qMul (qMul x y) z = qMul x (qMul y z) := by
  cases x; cases y; cases z
  unfold qMul
  apply quat_ext <;> grind

private theorem qMul_one_left (x : Quat) : qMul qOne x = x := by
  cases x; unfold qMul qOne; apply quat_ext <;> grind

private theorem qMul_one_right (x : Quat) : qMul x qOne = x := by
  cases x; unfold qMul qOne; apply quat_ext <;> grind

private theorem qMul_conj_right (x : Quat) (hx : onS3 x) : qMul x (qConj x) = qOne := by
  cases x; unfold onS3 qNormSq at hx; unfold qMul qConj qOne
  apply quat_ext <;> grind

private theorem qMul_conj_left (x : Quat) (hx : onS3 x) : qMul (qConj x) x = qOne := by
  cases x; unfold onS3 qNormSq at hx; unfold qMul qConj qOne
  apply quat_ext <;> grind

private theorem qConj_mul (x y : Quat) : qConj (qMul x y) = qMul (qConj y) (qConj x) := by
  cases x; cases y; unfold qConj qMul
  apply quat_ext <;> grind

private theorem qConj_conj (x : Quat) : qConj (qConj x) = x := by
  cases x; unfold qConj
  apply quat_ext <;> grind

private theorem onS3_qOne : onS3 qOne := by unfold onS3 qNormSq qOne; grind

private theorem onS3_qI : onS3 qI := by unfold onS3 qNormSq qI; grind

private theorem onS3_qJ : onS3 qJ := by unfold onS3 qNormSq qJ; grind

private theorem part5_S3_group :
    onS3 qOne ∧ onS3 qI ∧ onS3 qJ ∧
    (∀ x y, onS3 x → onS3 y → onS3 (qMul x y)) ∧
    (∀ x, onS3 x → onS3 (qConj x)) ∧
    (∀ x y z, qMul (qMul x y) z = qMul x (qMul y z)) ∧
    (∀ x, qMul qOne x = x ∧ qMul x qOne = x) ∧
    (∀ x, onS3 x → qMul x (qConj x) = qOne ∧ qMul (qConj x) x = qOne) ∧
    qMul qI qJ ≠ qMul qJ qI := by
  refine ⟨onS3_qOne, onS3_qI, onS3_qJ, ?_, ?_, qMul_assoc, ?_, ?_, ?_⟩
  · intro x y hx hy
    unfold onS3 at *
    rw [qNormSq_mul, hx, hy, Rat.mul_one]
  · intro x hx
    unfold onS3 at *
    rw [qNormSq_conj, hx]
  · intro x; exact ⟨qMul_one_left x, qMul_one_right x⟩
  · intro x hx; exact ⟨qMul_conj_right x hx, qMul_conj_left x hx⟩
  · intro h
    have h4 : (qMul qI qJ).d = (qMul qJ qI).d := congrArg Quat.d h
    unfold qMul qI qJ at h4
    grind

/-! ## Part 6: Maximal Abelian Torus `T ≅ S¹(ℚ)` inside `S³(ℚ)` -/

private theorem inMaxTorus_qI : inMaxTorus qI := ⟨onS3_qI, rfl, rfl⟩

private theorem part6_max_torus :
    (∀ p, onS1 p ↔ inMaxTorus (embedS1 p)) ∧
    (∀ p q, embedS1 (cMul p q) = qMul (embedS1 p) (embedS1 q)) ∧
    (∀ q, inMaxTorus q → ∃ p, onS1 p ∧ embedS1 p = q) ∧
    (∀ q, onS3 q →
      ((∀ t, inMaxTorus t → qMul q t = qMul t q) ↔ inMaxTorus q)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨a, b⟩
    unfold onS1 inMaxTorus onS3 qNormSq embedS1
    constructor
    · intro h; exact ⟨by grind, rfl, rfl⟩
    · intro ⟨h, _, _⟩; grind
  · intro ⟨a, b⟩ ⟨c, d⟩
    unfold embedS1 cMul qMul
    apply quat_ext <;> grind
  · intro ⟨a, b, c, d⟩ ⟨hnorm, hc, hd⟩
    refine ⟨(a, b), ?_, ?_⟩
    · unfold onS1; unfold onS3 qNormSq at hnorm; grind
    · unfold embedS1; apply quat_ext <;> grind
  · intro q hq
    constructor
    · intro hcomm
      have hi := hcomm qI inMaxTorus_qI
      have h3 : (qMul q qI).c = (qMul qI q).c := congrArg Quat.c hi
      have h4 : (qMul q qI).d = (qMul qI q).d := congrArg Quat.d hi
      cases q; unfold qMul qI at h3 h4
      exact ⟨hq, by grind, by grind⟩
    · intro ⟨_, hqc, hqd⟩ t ⟨_, htc, htd⟩
      cases q; cases t
      unfold qMul
      apply quat_ext <;> grind

/-! ## Part 7: Conjugation Hopf Map `π : S³(ℚ) → S²(ℚ)` and `T`-Coset Fibers -/

private theorem qAd_a (u q : Quat) (hu : onS3 u) : (qAd u q).a = q.a := by
  cases u; cases q
  unfold onS3 qNormSq at hu
  unfold qAd qMul qConj
  grind

private theorem qAd_qI_a (u : Quat) : (qAd u qI).a = 0 := by
  cases u; unfold qAd qMul qConj qI; grind

private theorem onS3_qAd (u q : Quat) (hu : onS3 u) (hq : onS3 q) : onS3 (qAd u q) := by
  unfold onS3 qAd at *
  rw [qNormSq_mul, qNormSq_mul, qNormSq_conj, hu, hq, Rat.mul_one, Rat.mul_one]

private theorem qAd_mul (u v q : Quat) : qAd (qMul u v) q = qAd u (qAd v q) := by
  unfold qAd
  simp only [qConj_mul, qMul_assoc]

private theorem hopfMap_eq_iff_qAd (u v : Quat) :
    hopfMap u = hopfMap v ↔ qAd u qI = qAd v qI := by
  unfold hopfMap
  constructor
  · intro h
    have hb : (qAd u qI).b = (qAd v qI).b := congrArg Prod.fst h
    have hc : (qAd u qI).c = (qAd v qI).c := congrArg (fun p => p.2.1) h
    have hd : (qAd u qI).d = (qAd v qI).d := congrArg (fun p => p.2.2) h
    exact quat_ext ((qAd_qI_a u).trans (qAd_qI_a v).symm) hb hc hd
  · intro h
    rw [h]

private theorem part7_hopf_fibration :
    (∀ u, onS3 u → onS2 (hopfMap u)) ∧
    (∀ u v, onS3 u → onS3 v →
      (hopfMap u = hopfMap v ↔ inMaxTorus (qMul (qConj u) v))) := by
  constructor
  · intro u hu
    have hw : onS3 (qAd u qI) := onS3_qAd u qI hu onS3_qI
    have ha : (qAd u qI).a = 0 := qAd_qI_a u
    unfold onS2 hopfMap
    unfold onS3 qNormSq at hw
    grind
  · intro u v hu hv
    rw [hopfMap_eq_iff_qAd]
    have hru : onS3 (qConj u) := by unfold onS3 at *; rw [qNormSq_conj, hu]
    have hr : onS3 (qMul (qConj u) v) := by
      unfold onS3 at *; rw [qNormSq_mul, hru, hv, Rat.mul_one]
    constructor
    · intro h
      have hcomm : qMul qI (qMul (qConj u) v) = qMul (qMul (qConj u) v) qI := by
        calc qMul qI (qMul (qConj u) v)
            = qMul (qMul qOne qI) (qMul (qConj u) v) := by rw [qMul_one_left]
          _ = qMul (qMul (qMul (qConj u) u) qI) (qMul (qConj u) v) := by rw [qMul_conj_left u hu]
          _ = qMul (qConj u) (qMul (qAd u qI) v) := by
              unfold qAd; rw [qMul_assoc, qMul_assoc, qMul_assoc, qMul_assoc]
          _ = qMul (qConj u) (qMul (qAd v qI) v) := by rw [h]
          _ = qMul (qConj u) (qMul (qMul v qI) (qMul (qConj v) v)) := by
              unfold qAd; rw [qMul_assoc]
          _ = qMul (qConj u) (qMul (qMul v qI) qOne) := by rw [qMul_conj_left v hv]
          _ = qMul (qMul (qConj u) v) qI := by rw [qMul_one_right, qMul_assoc]
      have h3 : (qMul qI (qMul (qConj u) v)).c = (qMul (qMul (qConj u) v) qI).c :=
        congrArg Quat.c hcomm
      have h4 : (qMul qI (qMul (qConj u) v)).d = (qMul (qMul (qConj u) v) qI).d :=
        congrArg Quat.d hcomm
      cases hq : qMul (qConj u) v with
      | mk a b c d =>
        rw [hq] at h3 h4 hr
        unfold qMul qI at h3 h4
        exact ⟨hr, by grind, by grind⟩
    · intro ⟨_, hrc, hrd⟩
      have hcomm : qMul (qMul (qConj u) v) qI = qMul qI (qMul (qConj u) v) := by
        cases hq : qMul (qConj u) v with
        | mk a b c d =>
          rw [hq] at hrc hrd
          unfold qMul qI
          apply quat_ext <;> grind
      have hvi : qMul v qI = qMul (qMul u qI) (qMul (qConj u) v) := by
        calc qMul v qI
            = qMul (qMul qOne v) qI := by rw [qMul_one_left]
          _ = qMul (qMul (qMul u (qConj u)) v) qI := by rw [qMul_conj_right u hu]
          _ = qMul u (qMul (qMul (qConj u) v) qI) := by simp only [qMul_assoc]
          _ = qMul u (qMul qI (qMul (qConj u) v)) := by rw [hcomm]
          _ = qMul (qMul u qI) (qMul (qConj u) v) := by rw [qMul_assoc]
      unfold qAd
      calc qMul (qMul u qI) (qConj u)
          = qMul (qMul u qI) (qMul (qConj u) qOne) := by rw [qMul_one_right]
        _ = qMul (qMul u qI) (qMul (qConj u) (qMul v (qConj v))) := by rw [qMul_conj_right v hv]
        _ = qMul (qMul (qMul u qI) (qMul (qConj u) v)) (qConj v) := by
            simp only [qMul_assoc]
        _ = qMul (qMul v qI) (qConj v) := by rw [← hvi]

/-! ## Part 8: Normalizer `N(T) = T ⊔ j T` and Space of Maximal Tori `ℝP²` -/

private theorem qAd_torus_of_torus (u t : Quat) (hu : inMaxTorus u) (ht : inMaxTorus t) :
    qAd u t = t := by
  rcases hu with ⟨hu3, huc, hud⟩
  rcases ht with ⟨_, htc, htd⟩
  cases u; cases t
  unfold onS3 qNormSq at hu3
  unfold qAd qMul qConj
  apply quat_ext <;> grind

private theorem qAd_qJ_torus (t : Quat) (ht : inMaxTorus t) :
    qAd qJ t = qConj t := by
  rcases ht with ⟨_, htc, htd⟩
  cases t
  unfold qAd qMul qConj qJ
  apply quat_ext <;> grind

private theorem inMaxTorus_qConj (t : Quat) (ht : inMaxTorus t) : inMaxTorus (qConj t) := by
  rcases ht with ⟨ht3, htc, htd⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold onS3 at *; rw [qNormSq_conj, ht3]
  · unfold qConj; grind
  · unfold qConj; grind

private theorem qAd_qJ_qI : qAd qJ qI = ⟨0, -1, 0, 0⟩ := by
  unfold qAd qMul qConj qI qJ
  apply quat_ext <;> grind

private theorem hopfMap_mul_qJ (u : Quat) :
    hopfMap (qMul u qJ) = s2Neg (hopfMap u) := by
  have h : qAd (qMul u qJ) qI = ⟨0, -(qAd u qI).b, -(qAd u qI).c, -(qAd u qI).d⟩ := by
    rw [qAd_mul, qAd_qJ_qI]
    cases u
    unfold qAd qMul qConj qI
    apply quat_ext <;> grind
  unfold hopfMap s2Neg
  rw [h]

private theorem part8_normalizer_and_RP2 :
    (∀ u, onS3 u →
      ((∀ t, inMaxTorus t → inMaxTorus (qAd u t)) ↔
        (inMaxTorus u ∨ inMaxTorus (qMul (qConj qJ) u)))) ∧
    (∀ u, ¬ (inMaxTorus u ∧ inMaxTorus (qMul (qConj qJ) u))) ∧
    (∀ u v, onS3 u → onS3 v →
      ((∀ q, (∃ t, inMaxTorus t ∧ q = qAd u t) ↔
             (∃ t, inMaxTorus t ∧ q = qAd v t)) ↔
        (hopfMap u = hopfMap v ∨ hopfMap u = s2Neg (hopfMap v)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    constructor
    · intro hnorm
      have hi := hnorm qI inMaxTorus_qI
      rcases hi with ⟨hw3, hwc, hwd⟩
      have hwa : (qAd u qI).a = 0 := qAd_qI_a u
      have hwb2 : (qAd u qI).b * (qAd u qI).b = 1 := by
        unfold onS3 qNormSq at hw3; grind
      have hwb : (qAd u qI).b = 1 ∨ (qAd u qI).b = -1 := by
        have hfac : ((qAd u qI).b - 1) * ((qAd u qI).b + 1) = 0 := by grind
        grind
      rcases hwb with h1 | hm1
      · left
        have h1q : qAd qOne qI = qI := by
          unfold qAd qMul qConj qOne qI; apply quat_ext <;> grind
        have heq : qAd u qI = qAd qOne qI := by
          rw [h1q]; exact quat_ext hwa h1 hwc hwd
        have hhopf : hopfMap qOne = hopfMap u := (hopfMap_eq_iff_qAd qOne u).mpr heq.symm
        have hmem := (part7_hopf_fibration.2 qOne u onS3_qOne hu).mp hhopf
        have h1u : qMul (qConj qOne) u = u := by
          cases u; unfold qMul qConj qOne; apply quat_ext <;> grind
        rwa [h1u] at hmem
      · right
        have heq : qAd qJ qI = qAd u qI := by
          rw [qAd_qJ_qI]
          apply quat_ext <;> grind
        have hhopf : hopfMap qJ = hopfMap u := (hopfMap_eq_iff_qAd qJ u).mpr heq
        exact (part7_hopf_fibration.2 qJ u onS3_qJ hu).mp hhopf
    · intro hcase t ht
      rcases hcase with huT | hjuT
      · rw [qAd_torus_of_torus u t huT ht]; exact ht
      · have hu_eq : u = qMul qJ (qMul (qConj qJ) u) := by
          rw [← qMul_assoc, qMul_conj_right qJ onS3_qJ, qMul_one_left]
        rw [hu_eq, qAd_mul, qAd_torus_of_torus _ t hjuT ht, qAd_qJ_torus t ht]
        exact inMaxTorus_qConj t ht
  · intro u ⟨⟨hu3, huc, hud⟩, ⟨_, h2c, h2d⟩⟩
    cases u
    unfold onS3 qNormSq at hu3
    unfold qMul qConj qJ at h2c h2d
    grind
  · intro u v hu hv
    constructor
    · intro heq_sets
      have hmem : ∃ t, inMaxTorus t ∧ qAd u qI = qAd v t :=
        (heq_sets (qAd u qI)).mp ⟨qI, inMaxTorus_qI, rfl⟩
      rcases hmem with ⟨t, ht, hqt⟩
      have hta : t.a = 0 := by
        have h1 : (qAd u qI).a = (qAd v t).a := congrArg Quat.a hqt
        rw [qAd_qI_a u, qAd_a v t hv] at h1
        exact h1.symm
      rcases ht with ⟨ht3, htc, htd⟩
      have htb2 : t.b * t.b = 1 := by
        unfold onS3 qNormSq at ht3; grind
      have htb : t.b = 1 ∨ t.b = -1 := by
        have hfac : (t.b - 1) * (t.b + 1) = 0 := by grind
        grind
      rcases htb with h1 | hm1
      · left
        have ht_eq : t = qI := by
          cases t; unfold qI; apply quat_ext <;> grind
        rw [ht_eq] at hqt
        exact (hopfMap_eq_iff_qAd u v).mpr hqt
      · right
        have ht_eq : t = qAd qJ qI := by
          rw [qAd_qJ_qI]; cases t; apply quat_ext <;> grind
        rw [ht_eq, ← qAd_mul] at hqt
        have hhopf : hopfMap u = hopfMap (qMul v qJ) := (hopfMap_eq_iff_qAd u (qMul v qJ)).mpr hqt
        rw [hopfMap_mul_qJ] at hhopf
        exact hhopf
    · intro hhopf q
      rcases hhopf with hpos | hneg
      · have hrT : inMaxTorus (qMul (qConj u) v) := (part7_hopf_fibration.2 u v hu hv).mp hpos
        have hv_eq : v = qMul u (qMul (qConj u) v) := by
          rw [← qMul_assoc, qMul_conj_right u hu, qMul_one_left]
        constructor
        · rintro ⟨t, ht, rfl⟩
          refine ⟨t, ht, ?_⟩
          rw [hv_eq, qAd_mul, qAd_torus_of_torus _ t hrT ht]
        · rintro ⟨t, ht, rfl⟩
          refine ⟨t, ht, ?_⟩
          rw [hv_eq, qAd_mul, qAd_torus_of_torus _ t hrT ht]
      · have huj3 : onS3 (qMul u qJ) := by
          have hj := onS3_qJ; unfold onS3 at *; rw [qNormSq_mul, hu, hj, Rat.mul_one]
        have hhopf2 : hopfMap (qMul u qJ) = hopfMap v := by
          rw [hopfMap_mul_qJ, hneg]
          unfold s2Neg
          cases hopfMap v with
          | mk x yz => cases yz with | mk y z => exact Prod.ext (by grind) (Prod.ext (by grind) (by grind))
        have hrT : inMaxTorus (qMul (qConj (qMul u qJ)) v) :=
          (part7_hopf_fibration.2 (qMul u qJ) v huj3 hv).mp hhopf2
        have hv_eq : v = qMul (qMul u qJ) (qMul (qConj (qMul u qJ)) v) := by
          rw [← qMul_assoc, qMul_conj_right (qMul u qJ) huj3, qMul_one_left]
        constructor
        · rintro ⟨t, ht, rfl⟩
          refine ⟨qConj t, inMaxTorus_qConj t ht, ?_⟩
          rw [hv_eq, qAd_mul, qAd_torus_of_torus _ (qConj t) hrT (inMaxTorus_qConj t ht),
              qAd_mul, qAd_qJ_torus (qConj t) (inMaxTorus_qConj t ht), qConj_conj]
        · rintro ⟨t, ht, rfl⟩
          refine ⟨qConj t, inMaxTorus_qConj t ht, ?_⟩
          rw [hv_eq, qAd_mul, qAd_torus_of_torus _ t hrT ht,
              qAd_mul, qAd_qJ_torus t ht]

end OMA.P_mo_84482

theorem OMA.solution : type_of% @OMA.S_mo_84482.main :=
  ⟨OMA.P_mo_84482.part1_hopf_rank_one,
   OMA.P_mo_84482.part2_root_system_1d,
   OMA.P_mo_84482.part2_empty_root_system,
   OMA.P_mo_84482.part2_A1_root_system,
   OMA.P_mo_84482.part3_dim_rigidity,
   OMA.P_mo_84482.part4_S1_group,
   OMA.P_mo_84482.part5_S3_group,
   OMA.P_mo_84482.part6_max_torus,
   OMA.P_mo_84482.part7_hopf_fibration,
   OMA.P_mo_84482.part8_normalizer_and_RP2⟩
