import OMAStatements.S_mo_356334

open OMA.S_mo_356334

namespace OMA.P_mo_356334

section GroupAndModule

lemma ab_add_zero (M : AbGrp) (a : M.Carrier) : M.add a M.zero = a := by
  rw [M.add_comm, M.zero_add]

lemma ab_add_neg (M : AbGrp) (a : M.Carrier) : M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.neg_add]

lemma ab_add_left_cancel (M : AbGrp) {a b c : M.Carrier} (h : M.add a b = M.add a c) :
    b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.neg_add, M.zero_add, M.zero_add] at h1
  exact h1

lemma ab_add_right_cancel (M : AbGrp) {a b c : M.Carrier} (h : M.add a c = M.add b c) :
    a = b := by
  apply ab_add_left_cancel M (a := c)
  rw [M.add_comm c a, M.add_comm c b]
  exact h

lemma ab_neg_zero (M : AbGrp) : M.neg M.zero = M.zero := by
  have h := M.neg_add M.zero
  rw [ab_add_zero] at h
  exact h

lemma ab_neg_neg (M : AbGrp) (a : M.Carrier) : M.neg (M.neg a) = a := by
  apply ab_add_left_cancel M (a := M.neg a)
  rw [ab_add_neg, M.neg_add]

lemma ab_neg_add (M : AbGrp) (a b : M.Carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  apply ab_add_left_cancel M (a := M.add a b)
  rw [ab_add_neg]
  calc
    M.zero = M.add M.zero M.zero := (M.zero_add M.zero).symm
    _ = M.add (M.add a (M.neg a)) (M.add b (M.neg b)) := by rw [ab_add_neg, ab_add_neg]
    _ = M.add a (M.add (M.neg a) (M.add b (M.neg b))) := M.add_assoc _ _ _
    _ = M.add a (M.add b (M.add (M.neg a) (M.neg b))) := by
      congr 1
      rw [← M.add_assoc, M.add_comm (M.neg a) b, M.add_assoc]
    _ = M.add (M.add a b) (M.add (M.neg a) (M.neg b)) := (M.add_assoc _ _ _).symm

lemma abNsmul_zero_right (M : AbGrp) (n : Nat) : abNsmul M n M.zero = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [abNsmul, ih, M.zero_add]

lemma abNsmul_add_right (M : AbGrp) (n : Nat) (x y : M.Carrier) :
    abNsmul M n (M.add x y) = M.add (abNsmul M n x) (abNsmul M n y) := by
  induction n with
  | zero => simp [abNsmul, M.zero_add]
  | succ n ih =>
    simp only [abNsmul, ih]
    rw [M.add_assoc, M.add_assoc]
    congr 1
    rw [← M.add_assoc, M.add_comm (abNsmul M n y) x, M.add_assoc]

lemma abNsmul_neg_right (M : AbGrp) (n : Nat) (x : M.Carrier) :
    abNsmul M n (M.neg x) = M.neg (abNsmul M n x) := by
  induction n with
  | zero => simp [abNsmul, ab_neg_zero]
  | succ n ih => simp [abNsmul, ih, ab_neg_add]

lemma abNsmul_add_left (M : AbGrp) (n m : Nat) (x : M.Carrier) :
    abNsmul M (n + m) x = M.add (abNsmul M n x) (abNsmul M m x) := by
  induction m with
  | zero => simp [abNsmul, ab_add_zero]
  | succ m ih =>
    change M.add (abNsmul M (n + m) x) x = M.add (abNsmul M n x) (M.add (abNsmul M m x) x)
    rw [ih, M.add_assoc]

lemma abZsmul_add_left (M : AbGrp) (a b : Int) (x : M.Carrier) :
    abZsmul M (a + b) x = M.add (abZsmul M a x) (abZsmul M b x) := by
  have hmix : ∀ n m : Nat,
      abZsmul M (Int.ofNat n + Int.negSucc m) x =
        M.add (abZsmul M (Int.ofNat n) x) (abZsmul M (Int.negSucc m) x) := by
    intro n m
    by_cases hle : m + 1 ≤ n
    · have heq : Int.ofNat n + Int.negSucc m = Int.ofNat (n - (m + 1)) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq]
      have hn : abNsmul M n x = M.add (abNsmul M (n - (m + 1)) x) (abNsmul M (m + 1) x) := by
        rw [← abNsmul_add_left]; congr 1; omega
      change abNsmul M (n - (m + 1)) x = M.add (abNsmul M n x) (M.neg (abNsmul M (m + 1) x))
      rw [hn, M.add_assoc, ab_add_neg, ab_add_zero]
    · have heq : Int.ofNat n + Int.negSucc m = Int.negSucc (m - n) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq]
      have hm : abNsmul M (m + 1) x = M.add (abNsmul M n x) (abNsmul M (m - n + 1) x) := by
        rw [← abNsmul_add_left]; congr 1; omega
      change M.neg (abNsmul M (m - n + 1) x) =
        M.add (abNsmul M n x) (M.neg (abNsmul M (m + 1) x))
      rw [hm, ab_neg_add, ← M.add_assoc, ab_add_neg, M.zero_add]
  cases a with
  | ofNat n =>
    cases b with
    | ofNat m =>
      change abNsmul M (n + m) x = M.add (abNsmul M n x) (abNsmul M m x)
      exact abNsmul_add_left M n m x
    | negSucc m => exact hmix n m
  | negSucc n =>
    cases b with
    | ofNat m =>
      rw [Int.add_comm, M.add_comm]
      exact hmix m n
    | negSucc m =>
      have heq : Int.negSucc n + Int.negSucc m = Int.negSucc (n + m + 1) := by
        simp only [Int.negSucc_eq]; omega
      rw [heq]
      change M.neg (abNsmul M (n + m + 2) x) =
        M.add (M.neg (abNsmul M (n + 1) x)) (M.neg (abNsmul M (m + 1) x))
      have hidx : n + m + 2 = (n + 1) + (m + 1) := by omega
      rw [hidx, abNsmul_add_left, ab_neg_add]

lemma gmod_act_zero {G : Grp} (M : GMod G) (g : G.Carrier) : M.act g M.ab.zero = M.ab.zero := by
  have h := M.act_add g M.ab.zero M.ab.zero
  rw [M.ab.zero_add] at h
  have h' : M.ab.add (M.act g M.ab.zero) M.ab.zero =
      M.ab.add (M.act g M.ab.zero) (M.act g M.ab.zero) := by
    rw [ab_add_zero]
    exact h
  exact (ab_add_left_cancel M.ab h').symm

lemma gmod_act_neg {G : Grp} (M : GMod G) (g : G.Carrier) (x : M.ab.Carrier) :
    M.act g (M.ab.neg x) = M.ab.neg (M.act g x) := by
  apply ab_add_left_cancel M.ab (a := M.act g x)
  rw [← M.act_add, ab_add_neg, gmod_act_zero, ab_add_neg]

lemma gmod_act_nsmul {G : Grp} (M : GMod G) (g : G.Carrier) (n : Nat) (x : M.ab.Carrier) :
    M.act g (abNsmul M.ab n x) = abNsmul M.ab n (M.act g x) := by
  induction n with
  | zero => exact gmod_act_zero M g
  | succ n ih => simp [abNsmul, M.act_add, ih]

lemma gmodHom_map_zero {G : Grp} {M N : GMod G} (f : GModHom M N) :
    f.toFun M.ab.zero = N.ab.zero := by
  have h := f.map_add M.ab.zero M.ab.zero
  rw [M.ab.zero_add] at h
  have h' : N.ab.add (f.toFun M.ab.zero) N.ab.zero =
      N.ab.add (f.toFun M.ab.zero) (f.toFun M.ab.zero) := by
    rw [ab_add_zero]
    exact h
  exact (ab_add_left_cancel N.ab h').symm

lemma gmodHom_map_neg {G : Grp} {M N : GMod G} (f : GModHom M N) (x : M.ab.Carrier) :
    f.toFun (M.ab.neg x) = N.ab.neg (f.toFun x) := by
  apply ab_add_left_cancel N.ab (a := f.toFun x)
  rw [← f.map_add, ab_add_neg, gmodHom_map_zero, ab_add_neg]

lemma grpQuot_map_one {G Q : Grp} (π : GrpQuot G Q) : π.toFun G.one = Q.one := by
  have hm := π.map_mul G.one G.one
  rw [G.one_mul] at hm
  have hmul := congrArg (Q.mul (Q.inv (π.toFun G.one))) hm
  rw [Q.inv_mul, ← Q.mul_assoc, Q.inv_mul, Q.one_mul] at hmul
  exact hmul.symm

lemma grpQuot_map_inv {G Q : Grp} (π : GrpQuot G Q) (g : G.Carrier) :
    π.toFun (G.inv g) = Q.inv (π.toFun g) := by
  have hm := π.map_mul g (G.inv g)
  rw [G.mul_inv, grpQuot_map_one] at hm
  have hmul := congrArg (Q.mul (Q.inv (π.toFun g))) hm
  rw [Q.mul_one, ← Q.mul_assoc, Q.inv_mul, Q.one_mul] at hmul
  exact hmul.symm

lemma cocycle_one {G : Grp} {M : GMod G} {c : G.Carrier → M.ab.Carrier} (hc : IsCocycle M c) :
    c G.one = M.ab.zero := by
  have h := hc G.one G.one
  rw [G.one_mul, M.act_one] at h
  have h' : M.ab.add (c G.one) M.ab.zero = M.ab.add (c G.one) (c G.one) := by
    rw [ab_add_zero]
    exact h
  exact (ab_add_left_cancel M.ab h').symm

lemma cohomEq_refl {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier) : CohomEq M c c := by
  refine ⟨M.ab.zero, fun g => ?_⟩
  simp [mapAdd, mapNeg, ab_add_neg, gmod_act_zero, ab_neg_zero, M.ab.zero_add]

lemma cohomEq_symm {G : Grp} {M : GMod G} {c₁ c₂ : G.Carrier → M.ab.Carrier}
    (h : CohomEq M c₁ c₂) : CohomEq M c₂ c₁ := by
  rcases h with ⟨m, hm⟩
  refine ⟨M.ab.neg m, fun g => ?_⟩
  have hg := congrArg M.ab.neg (hm g)
  simp only [mapAdd, mapNeg] at hg ⊢
  rw [ab_neg_add, ab_neg_neg, M.ab.add_comm (M.ab.neg (c₁ g)) (c₂ g)] at hg
  rw [hg, ab_neg_add, ab_neg_neg, gmod_act_neg]

lemma cohomEq_trans {G : Grp} {M : GMod G} {c₁ c₂ c₃ : G.Carrier → M.ab.Carrier}
    (h1 : CohomEq M c₁ c₂) (h2 : CohomEq M c₂ c₃) : CohomEq M c₁ c₃ := by
  rcases h1 with ⟨m1, hm1⟩
  rcases h2 with ⟨m2, hm2⟩
  refine ⟨M.ab.add m1 m2, fun g => ?_⟩
  have hg1 := hm1 g
  have hg2 := hm2 g
  simp only [mapAdd, mapNeg] at hg1 hg2 ⊢
  have hsum : M.ab.add (M.ab.add (c₁ g) (M.ab.neg (c₂ g)))
      (M.ab.add (c₂ g) (M.ab.neg (c₃ g))) =
      M.ab.add (M.ab.add (M.act g m1) (M.ab.neg m1))
      (M.ab.add (M.act g m2) (M.ab.neg m2)) := by rw [hg1, hg2]
  have hlhs : M.ab.add (M.ab.add (c₁ g) (M.ab.neg (c₂ g)))
      (M.ab.add (c₂ g) (M.ab.neg (c₃ g))) = M.ab.add (c₁ g) (M.ab.neg (c₃ g)) := by
    rw [M.ab.add_assoc, ← M.ab.add_assoc (M.ab.neg (c₂ g)), M.ab.neg_add, M.ab.zero_add]
  have hrhs : M.ab.add (M.ab.add (M.act g m1) (M.ab.neg m1))
      (M.ab.add (M.act g m2) (M.ab.neg m2)) =
      M.ab.add (M.act g (M.ab.add m1 m2)) (M.ab.neg (M.ab.add m1 m2)) := by
    rw [M.act_add, ab_neg_add]
    rw [M.ab.add_assoc, M.ab.add_assoc]
    congr 1
    rw [← M.ab.add_assoc, M.ab.add_comm (M.ab.neg m1) (M.act g m2), M.ab.add_assoc]
  rw [← hlhs, hsum, hrhs]

lemma cohomEq_zero_iff_coboundary {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier) :
    CohomEq M c (fun _ => M.ab.zero) ↔ IsCoboundary M c := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, fun g => ?_⟩
    have hg := hm g
    simp [mapAdd, mapNeg, ab_neg_zero, ab_add_zero] at hg
    exact hg
  · rintro ⟨m, hm⟩
    refine ⟨m, fun g => ?_⟩
    simp [mapAdd, mapNeg, ab_neg_zero, ab_add_zero, hm g]

lemma cohomEq_add {G : Grp} {M : GMod G} {a₁ a₂ b₁ b₂ : G.Carrier → M.ab.Carrier}
    (ha : CohomEq M a₁ a₂) (hb : CohomEq M b₁ b₂) :
    CohomEq M (mapAdd M a₁ b₁) (mapAdd M a₂ b₂) := by
  rcases ha with ⟨m1, hm1⟩
  rcases hb with ⟨m2, hm2⟩
  refine ⟨M.ab.add m1 m2, fun g => ?_⟩
  have h1 := hm1 g
  have h2 := hm2 g
  simp only [mapAdd, mapNeg] at h1 h2 ⊢
  rw [ab_neg_add]
  have hlhs : M.ab.add (M.ab.add (a₁ g) (b₁ g)) (M.ab.add (M.ab.neg (a₂ g)) (M.ab.neg (b₂ g))) =
      M.ab.add (M.ab.add (a₁ g) (M.ab.neg (a₂ g))) (M.ab.add (b₁ g) (M.ab.neg (b₂ g))) := by
    rw [M.ab.add_assoc, M.ab.add_assoc]
    congr 1
    rw [← M.ab.add_assoc, M.ab.add_comm (b₁ g) (M.ab.neg (a₂ g)), M.ab.add_assoc]
  rw [hlhs, h1, h2, M.act_add, ab_neg_add]
  rw [M.ab.add_assoc, M.ab.add_assoc]
  congr 1
  rw [← M.ab.add_assoc, M.ab.add_comm (M.ab.neg m1) (M.act g m2), M.ab.add_assoc]

lemma cohomEq_neg {G : Grp} {M : GMod G} {c₁ c₂ : G.Carrier → M.ab.Carrier}
    (h : CohomEq M c₁ c₂) : CohomEq M (mapNeg M c₁) (mapNeg M c₂) := by
  rcases h with ⟨m, hm⟩
  refine ⟨M.ab.neg m, fun g => ?_⟩
  have hg := congrArg M.ab.neg (hm g)
  simp only [mapAdd, mapNeg] at hg ⊢
  rw [ab_neg_add, ab_neg_neg, ab_neg_add, ab_neg_neg] at hg
  rw [gmod_act_neg, ab_neg_neg, ab_neg_neg]
  exact hg

lemma cohomEq_nsmul {G : Grp} {M : GMod G} {c₁ c₂ : G.Carrier → M.ab.Carrier}
    (k : Nat) (h : CohomEq M c₁ c₂) :
    CohomEq M (mapNsmul M k c₁) (mapNsmul M k c₂) := by
  rcases h with ⟨m, hm⟩
  refine ⟨abNsmul M.ab k m, fun g => ?_⟩
  have hg := hm g
  simp only [mapAdd, mapNeg, mapNsmul] at hg ⊢
  rw [← abNsmul_neg_right, ← abNsmul_add_right, hg, abNsmul_add_right,
    abNsmul_neg_right, gmod_act_nsmul]

lemma cohomEq_map_hom {G : Grp} {M N : GMod G} (f : GModHom M N)
    {c₁ c₂ : G.Carrier → M.ab.Carrier} (h : CohomEq M c₁ c₂) :
    CohomEq N (fun g => f.toFun (c₁ g)) (fun g => f.toFun (c₂ g)) := by
  rcases h with ⟨m, hm⟩
  refine ⟨f.toFun m, fun g => ?_⟩
  have hg := congrArg f.toFun (hm g)
  simp only [mapAdd, mapNeg] at hg ⊢
  rw [f.map_add, gmodHom_map_neg, f.map_add, gmodHom_map_neg, f.map_act] at hg
  exact hg

lemma isCocycle_map_hom {G : Grp} {M N : GMod G} (f : GModHom M N)
    {c : G.Carrier → M.ab.Carrier} (hc : IsCocycle M c) :
    IsCocycle N (fun g => f.toFun (c g)) := by
  intro g h
  dsimp only
  rw [hc g h, f.map_add, f.map_act]

lemma isCoboundary_inflate_of_isCoboundary {G Q : Grp} (π : GrpQuot G Q) (MQ : GMod Q)
    {c : Q.Carrier → MQ.ab.Carrier} (h : IsCoboundary MQ c) :
    IsCoboundary (inflateMod π MQ) (inflateCocycle π MQ c) := by
  rcases h with ⟨m, hm⟩
  exact ⟨m, fun g => hm (π.toFun g)⟩

end GroupAndModule

section Part1And2

theorem part1 :
    ∀ (G Q : Grp) (π : GrpQuot G Q) (MQ : GMod Q),
      (∀ c₁ c₂, IsCocycle MQ c₁ → IsCocycle MQ c₂ →
        CohomEq (inflateMod π MQ) (inflateCocycle π MQ c₁) (inflateCocycle π MQ c₂) →
        CohomEq MQ c₁ c₂) ∧
      (∀ c, IsCocycle (inflateMod π MQ) c →
        (VanishesOnKer π MQ c ↔
          ∃ cQ, IsCocycle MQ cQ ∧ c = inflateCocycle π MQ cQ)) := by
  intro G Q π MQ
  constructor
  · intro c₁ c₂ _ _ h
    rcases h with ⟨m, hm⟩
    refine ⟨m, fun q => ?_⟩
    rcases π.surj q with ⟨g, hg⟩
    have := hm g
    simp only [mapAdd, mapNeg, inflateCocycle, inflateMod] at this ⊢
    rw [← hg]
    exact this
  · intro c hc
    constructor
    · intro hv
      let chooseG : Q.Carrier → G.Carrier := fun q => Classical.choose (π.surj q)
      have hchoose : ∀ q, π.toFun (chooseG q) = q := fun q => Classical.choose_spec (π.surj q)
      have hwd : ∀ g₁ g₂, π.toFun g₁ = π.toFun g₂ → c g₁ = c g₂ := by
        intro g₁ g₂ heq
        have hker : π.toFun (G.mul (G.inv g₁) g₂) = Q.one := by
          rw [π.map_mul, grpQuot_map_inv, heq, Q.inv_mul]
        have hcg : g₂ = G.mul g₁ (G.mul (G.inv g₁) g₂) := by
          rw [← G.mul_assoc, G.mul_inv, G.one_mul]
        rw [hcg, hc, hv _ hker]
        simp only [inflateMod]
        rw [gmod_act_zero]
        exact (ab_add_zero MQ.ab (c g₁)).symm
      refine ⟨fun q => c (chooseG q), ?_, ?_⟩
      · intro q₁ q₂
        dsimp only
        have hπ : π.toFun (chooseG (Q.mul q₁ q₂)) = π.toFun (G.mul (chooseG q₁) (chooseG q₂)) := by
          rw [hchoose, π.map_mul, hchoose, hchoose]
        rw [hwd _ _ hπ, hc]
        simp only [inflateMod, hchoose]
      · funext g
        exact hwd g (chooseG (π.toFun g)) (hchoose (π.toFun g)).symm
    · rintro ⟨cQ, hcQ, rfl⟩ h hker
      simp only [inflateCocycle, hker]
      exact cocycle_one hcQ

theorem part2 :
    ∀ (G : Grp) (M : GMod G) (z : G.Carrier) (lam : Int),
      (∀ g, G.mul z g = G.mul g z) →
      (∀ x, M.act z x = abZsmul M.ab lam x) →
      ∀ c, IsCocycle M c →
        IsCoboundary M (mapZsmul M (lam - 1) c) := by
  intro G M z lam hcomm hact c hc
  refine ⟨c z, fun g => ?_⟩
  have h1 := hc z g
  have h2 := hc g z
  rw [hcomm g] at h1
  rw [hact (c g)] at h1
  have heq : M.ab.add (c z) (abZsmul M.ab lam (c g)) = M.ab.add (c g) (M.act g (c z)) := by
    rw [← h1, h2]
  have hsub : lam - 1 = lam + (-1) := rfl
  simp only [mapZsmul]
  rw [hsub, abZsmul_add_left]
  change M.ab.add (abZsmul M.ab lam (c g)) (M.ab.neg (abNsmul M.ab 1 (c g))) =
    M.ab.add (M.act g (c z)) (M.ab.neg (c z))
  have h1smul : abNsmul M.ab 1 (c g) = c g := by simp [abNsmul, M.ab.zero_add]
  rw [h1smul]
  apply ab_add_left_cancel M.ab (a := c z)
  rw [← M.ab.add_assoc, heq]
  rw [M.ab.add_assoc (c g) (M.act g (c z)) (M.ab.neg (c g))]
  rw [M.ab.add_comm (M.act g (c z)) (M.ab.neg (c g))]
  rw [← M.ab.add_assoc (c g) (M.ab.neg (c g)), ab_add_neg, M.ab.zero_add]
  rw [← M.ab.add_assoc, M.ab.add_comm (c z) (M.act g (c z)), M.ab.add_assoc, ab_add_neg, ab_add_zero]

end Part1And2

section FGAbLemmas

variable {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)

lemma fgAb_ext {x y : FGAb r ds} (h1 : ∀ i, x.1 i = y.1 i)
    (h2 : ∀ j, (x.2 j).val = (y.2 j).val) : x = y := by
  cases x with
  | mk x1 x2 =>
    cases y with
    | mk y1 y2 =>
      congr 1
      · funext i; exact h1 i
      · funext j; exact Fin.ext (h2 j)

lemma fgAdd_assoc (x y z : FGAb r ds) :
    fgAdd hpos (fgAdd hpos x y) z = fgAdd hpos x (fgAdd hpos y z) := by
  apply fgAb_ext
  · intro i; exact Int.add_assoc _ _ _
  · intro j
    simp only [fgAdd]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

lemma fgAdd_comm (x y : FGAb r ds) : fgAdd hpos x y = fgAdd hpos y x := by
  apply fgAb_ext
  · intro i; exact Int.add_comm _ _
  · intro j; simp only [fgAdd]; rw [Nat.add_comm]

lemma fgZero_add (x : FGAb r ds) : fgAdd hpos (fgZero hpos) x = x := by
  apply fgAb_ext
  · intro i; exact Int.zero_add _
  · intro j
    simp only [fgAdd, fgZero, Nat.zero_add]
    exact Nat.mod_eq_of_lt (x.2 j).isLt

lemma fgAdd_zero (x : FGAb r ds) : fgAdd hpos x (fgZero hpos) = x := by
  rw [fgAdd_comm, fgZero_add]

lemma fgNeg_add (x : FGAb r ds) : fgAdd hpos (fgNeg hpos x) x = fgZero hpos := by
  apply fgAb_ext
  · intro i; exact Int.add_left_neg _
  · intro j
    simp only [fgAdd, fgNeg, fgZero]
    rw [Nat.mod_add_mod]
    have hle : (x.2 j).val ≤ ds.get j := Nat.le_of_lt (x.2 j).isLt
    rw [Nat.sub_add_cancel hle, Nat.mod_self]

lemma fgAdd_neg (x : FGAb r ds) : fgAdd hpos x (fgNeg hpos x) = fgZero hpos := by
  rw [fgAdd_comm, fgNeg_add]

lemma fgNeg_zero : fgNeg hpos (fgZero (r := r) hpos) = fgZero (r := r) hpos := by
  apply fgAb_ext
  · intro i; simp [fgNeg, fgZero]
  · intro j; simp [fgNeg, fgZero, Nat.mod_self]

lemma fgAdd_left_cancel {x y z : FGAb r ds} (h : fgAdd hpos x y = fgAdd hpos x z) : y = z := by
  have h1 := congrArg (fgAdd hpos (fgNeg hpos x)) h
  rw [← fgAdd_assoc, ← fgAdd_assoc, fgNeg_add, fgZero_add, fgZero_add] at h1
  exact h1

lemma fgSub_eq_zero_iff {x y : FGAb r ds} :
    fgAdd hpos x (fgNeg hpos y) = fgZero hpos ↔ x = y := by
  constructor
  · intro h
    apply fgAdd_left_cancel hpos (x := fgNeg hpos y)
    rw [fgAdd_comm hpos (fgNeg hpos y) x, h, fgNeg_add]
  · rintro rfl; exact fgAdd_neg hpos x

lemma fgNsmul_zero_left (x : FGAb r ds) : fgNsmul hpos 0 x = fgZero hpos := by
  apply fgAb_ext
  · intro i; simp [fgNsmul, fgZero]
  · intro j; simp [fgNsmul, fgZero]

lemma fgNsmul_zero_right (k : Nat) :
    fgNsmul hpos k (fgZero (r := r) hpos) = fgZero (r := r) hpos := by
  apply fgAb_ext
  · intro i; simp [fgNsmul, fgZero]
  · intro j; simp [fgNsmul, fgZero]

lemma fgNsmul_one_left (x : FGAb r ds) : fgNsmul hpos 1 x = x := by
  apply fgAb_ext
  · intro i; simp [fgNsmul]
  · intro j
    simp only [fgNsmul, Nat.one_mul]
    exact Nat.mod_eq_of_lt (x.2 j).isLt

lemma fgNsmul_succ_left (k : Nat) (x : FGAb r ds) :
    fgNsmul hpos (k + 1) x = fgAdd hpos (fgNsmul hpos k x) x := by
  apply fgAb_ext
  · intro i
    simp only [fgNsmul, fgAdd, Int.natCast_add, Int.natCast_one]
    rw [Int.add_mul, Int.one_mul]
  · intro j
    simp only [fgNsmul, fgAdd]
    rw [Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]

lemma fgNsmul_add_right (k : Nat) (x y : FGAb r ds) :
    fgNsmul hpos k (fgAdd hpos x y) = fgAdd hpos (fgNsmul hpos k x) (fgNsmul hpos k y) := by
  apply fgAb_ext
  · intro i
    simp only [fgNsmul, fgAdd, Int.mul_add]
  · intro j
    simp only [fgNsmul, fgAdd]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_mod_mod, Nat.mul_add]

lemma fgNsmul_neg_right (k : Nat) (x : FGAb r ds) :
    fgNsmul hpos k (fgNeg hpos x) = fgNeg hpos (fgNsmul hpos k x) := by
  apply fgAdd_left_cancel hpos (x := fgNsmul hpos k x)
  rw [← fgNsmul_add_right, fgAdd_neg, fgNsmul_zero_right, fgAdd_neg]

lemma fgNsmul_mul_left (a b : Nat) (x : FGAb r ds) :
    fgNsmul hpos (a * b) x = fgNsmul hpos a (fgNsmul hpos b x) := by
  apply fgAb_ext
  · intro i
    simp only [fgNsmul, Int.natCast_mul, Int.mul_assoc]
  · intro j
    simp only [fgNsmul]
    rw [Nat.mul_mod_mod, Nat.mul_assoc]

lemma fgMulSub_zero (m : Nat) : fgMulSub hpos m (fgZero (r := r) hpos) :=
  ⟨fgZero (r := r) hpos, (fgNsmul_zero_right hpos m).symm⟩

lemma fgMulSub_add {m : Nat} {x y : FGAb r ds} (hx : fgMulSub hpos m x) (hy : fgMulSub hpos m y) :
    fgMulSub hpos m (fgAdd hpos x y) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨fgAdd hpos a b, (fgNsmul_add_right hpos m a b).symm⟩

lemma fgMulSub_neg {m : Nat} {x : FGAb r ds} (hx : fgMulSub hpos m x) :
    fgMulSub hpos m (fgNeg hpos x) := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨fgNeg hpos a, (fgNsmul_neg_right hpos m a).symm⟩

lemma fgMulSub_dvd {m n : Nat} (hdvd : m ∣ n) {x : FGAb r ds} (hx : fgMulSub hpos n x) :
    fgMulSub hpos m x := by
  rcases hdvd with ⟨k, rfl⟩
  rcases hx with ⟨y, rfl⟩
  exact ⟨fgNsmul hpos k y, fgNsmul_mul_left hpos m k y⟩

lemma fgSubgroup_nsmul (U : FGSubgroup r hpos) (k : Nat) {x : FGAb r ds} (hx : U.mem x) :
    U.mem (fgNsmul hpos k x) := by
  induction k with
  | zero => rw [fgNsmul_zero_left]; exact U.zero_mem
  | succ k ih => rw [fgNsmul_succ_left]; exact U.add_mem ih hx

def fgZsmul (k : Int) (x : FGAb r ds) : FGAb r ds :=
  match k with
  | Int.ofNat n => fgNsmul hpos n x
  | Int.negSucc n => fgNeg hpos (fgNsmul hpos (n + 1) x)

lemma fgZsmul_add_left (a b : Int) (x : FGAb r ds) :
    fgZsmul hpos (a + b) x = fgAdd hpos (fgZsmul hpos a x) (fgZsmul hpos b x) := by
  let M : AbGrp := {
    Carrier := FGAb r ds
    zero := fgZero hpos
    add := fgAdd hpos
    neg := fgNeg hpos
    add_assoc := fgAdd_assoc hpos
    add_comm := fgAdd_comm hpos
    zero_add := fgZero_add hpos
    neg_add := fgNeg_add hpos
  }
  have hns : ∀ n y, abNsmul M n y = fgNsmul hpos n y := by
    intro n y
    induction n with
    | zero => exact (fgNsmul_zero_left hpos y).symm
    | succ n ih =>
      change fgAdd hpos (abNsmul M n y) y = fgNsmul hpos (n + 1) y
      rw [ih, ← fgNsmul_succ_left]
  have hzs : ∀ k y, abZsmul M k y = fgZsmul hpos k y := by
    intro k y
    cases k with
    | ofNat n => exact hns n y
    | negSucc n =>
      change fgNeg hpos (abNsmul M (n + 1) y) = fgNeg hpos (fgNsmul hpos (n + 1) y)
      rw [hns]
  rw [← hzs, ← hzs, ← hzs]
  exact abZsmul_add_left M a b x

lemma fgZsmul_mul_nat (u : Int) (a : Nat) (x : FGAb r ds) :
    fgZsmul hpos (u * (a : Int)) x = fgZsmul hpos u (fgNsmul hpos a x) := by
  cases u with
  | ofNat n =>
    have h : Int.ofNat n * (a : Int) = Int.ofNat (n * a) := rfl
    rw [h]
    exact fgNsmul_mul_left hpos n a x
  | negSucc n =>
    have h : Int.negSucc n * (a : Int) = -((n + 1) * a : Int) := by
      rw [Int.negSucc_eq]
      grind
    have hmul : ∀ m : Nat, fgZsmul hpos (-(m : Int)) x = fgNeg hpos (fgNsmul hpos m x) := by
      intro m
      cases m with
      | zero =>
        change fgNsmul hpos 0 x = fgNeg hpos (fgNsmul hpos 0 x)
        rw [fgNsmul_zero_left, fgNeg_zero]
      | succ m => rfl
    have heq : -((n + 1) * a : Int) = -((((n + 1) * a : Nat) : Int)) := rfl
    rw [h, heq, hmul]
    change fgNeg hpos (fgNsmul hpos ((n + 1) * a) x) =
      fgNeg hpos (fgNsmul hpos (n + 1) (fgNsmul hpos a x))
    rw [fgNsmul_mul_left]

lemma fgZsmul_nsmul_comm (u : Int) (a : Nat) (x : FGAb r ds) :
    fgZsmul hpos u (fgNsmul hpos a x) = fgNsmul hpos a (fgZsmul hpos u x) := by
  cases u with
  | ofNat n =>
    change fgNsmul hpos n (fgNsmul hpos a x) = fgNsmul hpos a (fgNsmul hpos n x)
    rw [← fgNsmul_mul_left, ← fgNsmul_mul_left, Nat.mul_comm]
  | negSucc n =>
    change fgNeg hpos (fgNsmul hpos (n + 1) (fgNsmul hpos a x)) =
      fgNsmul hpos a (fgNeg hpos (fgNsmul hpos (n + 1) x))
    rw [fgNsmul_neg_right, ← fgNsmul_mul_left, ← fgNsmul_mul_left, Nat.mul_comm]

lemma fgZsmul_one_left (x : FGAb r ds) : fgZsmul hpos 1 x = x :=
  fgNsmul_one_left hpos x

end FGAbLemmas

section NumberTheory

lemma bezout_int : ∀ (a b : Nat), ∃ u v : Int, u * (a : Int) + v * (b : Int) = (Nat.gcd a b : Int) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    cases a with
    | zero =>
      exact ⟨0, 1, by simp [Nat.gcd_zero_left]⟩
    | succ a' =>
      have hpos : 0 < a' + 1 := Nat.succ_pos a'
      have hlt : b % (a' + 1) < a' + 1 := Nat.mod_lt b hpos
      rcases ih (b % (a' + 1)) hlt (a' + 1) with ⟨u, v, huv⟩
      refine ⟨v - u * ((b / (a' + 1) : Nat) : Int), u, ?_⟩
      have hrec : Nat.gcd (a' + 1) b = Nat.gcd (b % (a' + 1)) (a' + 1) := Nat.gcd_rec (a' + 1) b
      rw [hrec, ← huv]
      have hdiv : ((a' + 1 : Nat) : Int) * ((b / (a' + 1) : Nat) : Int) + ((b % (a' + 1) : Nat) : Int) = (b : Int) := by
        exact_mod_cast Nat.div_add_mod b (a' + 1)
      grind

lemma gcd_one_mul_sub {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    {a b : Nat} (hg : Nat.gcd a b = 1) {x : FGAb r ds}
    (ha : fgMulSub hpos a x) (hb : fgMulSub hpos b x) :
    fgMulSub hpos (a * b) x := by
  rcases ha with ⟨y, hy⟩
  rcases hb with ⟨z, hz⟩
  rcases bezout_int a b with ⟨u, v, huv⟩
  rw [hg] at huv
  refine ⟨fgAdd hpos (fgZsmul hpos u z) (fgZsmul hpos v y), ?_⟩
  have hx : x = fgZsmul hpos (u * (a : Int) + v * (b : Int)) x := by
    rw [huv, Int.natCast_one, fgZsmul_one_left]
  calc
    x = fgZsmul hpos (u * (a : Int) + v * (b : Int)) x := hx
    _ = fgAdd hpos (fgZsmul hpos u (fgNsmul hpos a x)) (fgZsmul hpos v (fgNsmul hpos b x)) := by
      rw [fgZsmul_add_left, fgZsmul_mul_nat, fgZsmul_mul_nat]
    _ = fgAdd hpos (fgZsmul hpos u (fgNsmul hpos a (fgNsmul hpos b z)))
          (fgZsmul hpos v (fgNsmul hpos b (fgNsmul hpos a y))) := by
      rw [← hz, ← hy]
    _ = fgNsmul hpos (a * b) (fgAdd hpos (fgZsmul hpos u z) (fgZsmul hpos v y)) := by
      rw [← fgNsmul_mul_left, ← fgNsmul_mul_left]
      rw [fgNsmul_add_right]
      rw [fgZsmul_nsmul_comm hpos u (a * b) z, fgZsmul_nsmul_comm hpos v (b * a) y,
        Nat.mul_comm b a]

lemma gcd_one_cancel_zero {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    {a b : Nat} (hg : Nat.gcd a b = 1) {x : FGAb r ds}
    (ha : fgNsmul hpos a x = fgZero hpos) (hb : fgNsmul hpos b x = fgZero hpos) :
    x = fgZero hpos := by
  rcases bezout_int a b with ⟨u, v, huv⟩
  rw [hg] at huv
  have hx : x = fgZsmul hpos (u * (a : Int) + v * (b : Int)) x := by
    rw [huv, Int.natCast_one, fgZsmul_one_left]
  have hz0 : ∀ w : Int, fgZsmul hpos w (fgZero (r := r) hpos) = fgZero (r := r) hpos := by
    intro w
    cases w with
    | ofNat n => exact fgNsmul_zero_right hpos n
    | negSucc n =>
      change fgNeg hpos (fgNsmul hpos (n + 1) (fgZero hpos)) = fgZero hpos
      rw [fgNsmul_zero_right, fgNeg_zero]
  rw [hx, fgZsmul_add_left, fgZsmul_mul_nat, fgZsmul_mul_nat, ha, hb, hz0, hz0, fgZero_add]

lemma gcd_mul_right_eq_one {a b c : Nat} (h1 : Nat.gcd a b = 1) (h2 : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  rcases bezout_int a b with ⟨u1, v1, h1'⟩
  rcases bezout_int a c with ⟨u2, v2, h2'⟩
  rw [h1] at h1'
  rw [h2] at h2'
  have hprod : (u1 * (a : Int) + v1 * (b : Int)) * (u2 * (a : Int) + v2 * (c : Int)) = 1 := by
    rw [h1', h2']; simp
  have hd_a : (Nat.gcd a (b * c) : Int) ∣ (a : Int) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a (b * c))
  have hd_bc : (Nat.gcd a (b * c) : Int) ∣ ((b * c : Nat) : Int) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a (b * c))
  have hd1 : (Nat.gcd a (b * c) : Int) ∣ 1 := by
    rw [← hprod]
    have hexp : (u1 * (a : Int) + v1 * (b : Int)) * (u2 * (a : Int) + v2 * (c : Int)) =
        (u1 * u2 * (a : Int) + u1 * v2 * (c : Int) + v1 * u2 * (b : Int)) * (a : Int) +
        (v1 * v2) * ((b * c : Nat) : Int) := by
      push_cast
      grind
    rw [hexp]
    exact Int.dvd_add (Int.dvd_trans hd_a (Int.dvd_mul_left _ _))
      (Int.dvd_trans hd_bc (Int.dvd_mul_left _ _))
  have hnat : Nat.gcd a (b * c) ∣ 1 := Int.natCast_dvd_natCast.mp hd1
  exact Nat.dvd_one.mp hnat

lemma gcd_pow_right_eq_one {d ell : Nat} (hg : Nat.gcd d ell = 1) (k : Nat) :
    Nat.gcd d (ell ^ k) = 1 := by
  induction k with
  | zero => simp [Nat.gcd_one_right]
  | succ k ih =>
    rw [Nat.pow_succ]
    exact gcd_mul_right_eq_one ih hg

lemma exists_pow_mul_coprime_dvd (ell : Nat) (hell : 2 ≤ ell) :
    ∀ m : Nat, 1 ≤ m → ∃ b d : Nat, Nat.gcd d ell = 1 ∧ m ∣ ell ^ b * d := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hg : Nat.gcd m ell = 1
    · exact ⟨0, m, hg, by simp⟩
    · have hg_pos : 0 < Nat.gcd m ell := Nat.gcd_pos_of_pos_left ell hm
      have hg_ge2 : 2 ≤ Nat.gcd m ell := by omega
      have hgm : Nat.gcd m ell ∣ m := Nat.gcd_dvd_left m ell
      have hge : Nat.gcd m ell ∣ ell := Nat.gcd_dvd_right m ell
      rcases hgm with ⟨m', hm'⟩
      have hm'_pos : 1 ≤ m' := by
        cases m' with
        | zero => simp at hm'; omega
        | succ k => omega
      have hm'_lt : m' < m := by
        have : m' * 2 ≤ m' * Nat.gcd m ell := Nat.mul_le_mul_left m' hg_ge2
        rw [Nat.mul_comm m' (Nat.gcd m ell)] at this
        omega
      rcases ih m' hm'_lt hm'_pos with ⟨b, d, hd, hdvd⟩
      refine ⟨b + 1, d, hd, ?_⟩
      rw [hm', Nat.pow_succ]
      rcases hge with ⟨q, hq⟩
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t * q, ?_⟩
      generalize hg_eq : Nat.gcd m ell = g at *
      calc
        ell ^ b * ell * d = ell ^ b * d * ell := by
          rw [Nat.mul_assoc (ell ^ b) ell d, Nat.mul_comm ell d, ← Nat.mul_assoc]
        _ = ell ^ b * d * (g * q) := by rw [hq]
        _ = (g * (ell ^ b * d)) * q := by
          rw [← Nat.mul_assoc, Nat.mul_comm (ell ^ b * d) g]
        _ = g * (m' * t) * q := by rw [ht]
        _ = g * m' * (t * q) := by
          rw [← Nat.mul_assoc g m' t, Nat.mul_assoc]

lemma exists_prime_dvd (m : Nat) (hm : 2 ≤ m) : ∃ p, IsPrime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : ∀ a b : Nat, m = a * b → a = 1 ∨ b = 1
    · exact ⟨m, ⟨hm, hp⟩, ⟨1, (Nat.mul_one m).symm⟩⟩
    · have hex : ∃ a b : Nat, m = a * b ∧ a ≠ 1 ∧ b ≠ 1 := by
        apply Classical.byContradiction
        intro hno
        apply hp
        intro a b hab
        apply Classical.byContradiction
        intro hneither
        apply hno
        refine ⟨a, b, hab, ?_, ?_⟩
        · intro ha; exact hneither (Or.inl ha)
        · intro hb; exact hneither (Or.inr hb)
      rcases hex with ⟨a, b, hab, ha1, hb1⟩
      have ha_pos : 1 ≤ a := by
        cases a with
        | zero => simp at hab; omega
        | succ k => omega
      have hb_pos : 1 ≤ b := by
        cases b with
        | zero => simp at hab; omega
        | succ k => omega
      have ha_ge2 : 2 ≤ a := by omega
      have hb_ge2 : 2 ≤ b := by omega
      have ha_lt : a < m := by
        have : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb_ge2
        omega
      rcases ih a ha_lt ha_ge2 with ⟨p, hp', hpa⟩
      exact ⟨p, hp', Nat.dvd_trans hpa ⟨b, hab⟩⟩

lemma isPrime_coprime_of_not_dvd {p n : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ n) :
    Nat.gcd p n = 1 := by
  have hd : Nat.gcd p n ∣ p := Nat.gcd_dvd_left p n
  rcases hd with ⟨k, hk⟩
  rcases hp.2 _ _ hk with h1 | h2
  · exact h1
  · exfalso
    rw [h2, Nat.mul_one] at hk
    apply hnd
    rw [hk]
    exact Nat.gcd_dvd_right p n

lemma split_prime_pow (p : Nat) (hp : IsPrime p) :
    ∀ m : Nat, 1 ≤ m → ∃ e m', 1 ≤ m' ∧ ¬ p ∣ m' ∧ m = p ^ e * m' := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hd : p ∣ m
    · rcases hd with ⟨m', hm'⟩
      have hm'_pos : 1 ≤ m' := by
        cases m' with
        | zero => simp at hm'; omega
        | succ k => omega
      have hm'_lt : m' < m := by
        have : m' * 2 ≤ m' * p := Nat.mul_le_mul_left m' hp.1
        rw [Nat.mul_comm m' p] at this
        omega
      rcases ih m' hm'_lt hm'_pos with ⟨e, m'', hm''_pos, hnd, heq⟩
      refine ⟨e + 1, m'', hm''_pos, hnd, ?_⟩
      rw [hm', heq, Nat.pow_succ]
      calc
        p * (p ^ e * m'') = (p * p ^ e) * m'' := (Nat.mul_assoc _ _ _).symm
        _ = (p ^ e * p) * m'' := by rw [Nat.mul_comm p (p ^ e)]
        _ = p ^ e * p * m'' := rfl
    · exact ⟨0, m, hm, hd, by simp⟩

lemma nat_pow_pos {ell : Nat} (hell : 2 ≤ ell) (N : Nat) : 0 < ell ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih (by omega)

end NumberTheory

section KummerLemmas

variable {r : Nat} {ds : List Nat} {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
variable {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl}

lemma kummer_cohom_nsmul (K : KummerSystem r hpos ell Gk Gl π)
    (N k : Nat) (x : FGAb r ds) :
    CohomEq (inflateMod π (K.torsMod N))
      (K.kummer N (fgNsmul hpos k x))
      (mapNsmul (inflateMod π (K.torsMod N)) k (K.kummer N x)) := by
  induction k with
  | zero =>
    rw [fgNsmul_zero_left]
    exact K.kummer_zero N
  | succ k ih =>
    rw [fgNsmul_succ_left]
    apply cohomEq_trans (K.kummer_add N _ x)
    exact cohomEq_add ih (cohomEq_refl _ _)

lemma kummer_cohom_neg (K : KummerSystem r hpos ell Gk Gl π)
    (N : Nat) (x : FGAb r ds) :
    CohomEq (inflateMod π (K.torsMod N))
      (K.kummer N (fgNeg hpos x))
      (mapNeg (inflateMod π (K.torsMod N)) (K.kummer N x)) := by
  have h1 : CohomEq (inflateMod π (K.torsMod N))
      (mapAdd (inflateMod π (K.torsMod N)) (K.kummer N (fgNeg hpos x)) (K.kummer N x))
      (fun _ => (K.torsMod N).ab.zero) := by
    apply cohomEq_trans (cohomEq_symm (K.kummer_add N (fgNeg hpos x) x))
    rw [fgNeg_add]
    exact K.kummer_zero N
  have h2 := cohomEq_add h1 (cohomEq_refl (inflateMod π (K.torsMod N))
    (mapNeg (inflateMod π (K.torsMod N)) (K.kummer N x)))
  let M := inflateMod π (K.torsMod N)
  have hl : mapAdd M (mapAdd M (K.kummer N (fgNeg hpos x)) (K.kummer N x))
      (mapNeg M (K.kummer N x)) = K.kummer N (fgNeg hpos x) := by
    funext g
    simp only [M, inflateMod, mapAdd, mapNeg]
    rw [(K.torsMod N).ab.add_assoc, ab_add_neg, ab_add_zero]
  have hr : mapAdd M (fun _ => M.ab.zero) (mapNeg M (K.kummer N x)) =
      mapNeg M (K.kummer N x) := by
    funext g
    simp only [mapAdd, M.ab.zero_add]
  change CohomEq M (mapAdd M (mapAdd M (K.kummer N (fgNeg hpos x)) (K.kummer N x))
    (mapNeg M (K.kummer N x))) (mapAdd M (fun _ => M.ab.zero) (mapNeg M (K.kummer N x))) at h2
  rw [hl, hr] at h2
  exact h2

lemma kummer_cohom_congr (K : KummerSystem r hpos ell Gk Gl π)
    (N : Nat) {x y : FGAb r ds}
    (h : fgMulSub hpos (ell ^ N) (fgAdd hpos x (fgNeg hpos y))) :
    CohomEq (inflateMod π (K.torsMod N)) (K.kummer N x) (K.kummer N y) := by
  let M := inflateMod π (K.torsMod N)
  have hk0 : CohomEq M (K.kummer N (fgAdd hpos x (fgNeg hpos y))) (fun _ => M.ab.zero) :=
    (K.kummer_ker N _).mpr h
  have h1 : CohomEq M (mapAdd M (K.kummer N x) (mapNeg M (K.kummer N y))) (fun _ => M.ab.zero) :=
    cohomEq_trans (cohomEq_add (cohomEq_refl M _) (cohomEq_symm (kummer_cohom_neg K N y)))
      (cohomEq_trans (cohomEq_symm (K.kummer_add N x (fgNeg hpos y))) hk0)
  have h2 := cohomEq_add h1 (cohomEq_refl M (K.kummer N y))
  have hl : mapAdd M (mapAdd M (K.kummer N x) (mapNeg M (K.kummer N y))) (K.kummer N y) =
      K.kummer N x := by
    funext g
    simp only [M, inflateMod, mapAdd, mapNeg]
    rw [(K.torsMod N).ab.add_assoc, (K.torsMod N).ab.neg_add, ab_add_zero]
  have hr : mapAdd M (fun _ => M.ab.zero) (K.kummer N y) = K.kummer N y := by
    funext g
    simp only [M, inflateMod, mapAdd]
    rw [(K.torsMod N).ab.zero_add]
  rw [hl, hr] at h2
  exact h2

lemma inCongLevel_congr (K : KummerSystem r hpos ell Gk Gl π)
    (N : Nat) {x y : FGAb r ds}
    (h : fgMulSub hpos (ell ^ N) (fgAdd hpos x (fgNeg hpos y))) :
    InCongLevel K N x → InCongLevel K N y := by
  rintro ⟨c, hc, hv, hceq⟩
  exact ⟨c, hc, hv, cohomEq_trans (cohomEq_symm (kummer_cohom_congr K N h)) hceq⟩

lemma inCongLevel_step (K : KummerSystem r hpos ell Gk Gl π)
    (N : Nat) {x : FGAb r ds} (h : InCongLevel K (N + 1) x) :
    InCongLevel K N x := by
  rcases h with ⟨c, hc, hv, hceq⟩
  refine ⟨fun g => (K.proj N).toFun (c g), ?_, ?_, ?_⟩
  · intro g₁ g₂
    have := hc g₁ g₂
    simp only [inflateMod] at this ⊢
    rw [this, (K.proj N).map_add, (K.proj N).map_act]
  · intro g hg
    dsimp only
    rw [hv g hg]
    exact gmodHom_map_zero (K.proj N)
  · apply cohomEq_trans (cohomEq_symm (K.kummer_compat N x))
    let pInfl : GModHom (inflateMod π (K.torsMod (N + 1))) (inflateMod π (K.torsMod N)) := {
      toFun := (K.proj N).toFun
      map_add := (K.proj N).map_add
      map_act := fun g z => (K.proj N).map_act (π.toFun g) z
    }
    exact cohomEq_map_hom pInfl hceq

lemma inCongLevel_le (K : KummerSystem r hpos ell Gk Gl π)
    {m N : Nat} (hle : m ≤ N) {x : FGAb r ds} (h : InCongLevel K N x) :
    InCongLevel K m x := by
  induction N with
  | zero =>
    have : m = 0 := by omega
    subst this; exact h
  | succ N ih =>
    by_cases heq : m = N + 1
    · subst heq; exact h
    · exact ih (by omega) (inCongLevel_step K N h)

lemma ellAdic_le {seq : Nat → FGAb r ds} (hseq : IsEllAdicElem hpos ell seq)
    {m N : Nat} (hle : m ≤ N) :
    fgMulSub hpos (ell ^ m) (fgAdd hpos (seq N) (fgNeg hpos (seq m))) := by
  induction N with
  | zero =>
    have : m = 0 := by omega
    subst this
    rw [fgAdd_neg]
    exact ⟨fgZero hpos, by apply fgAb_ext <;> intro i <;> simp [fgNsmul, fgZero]⟩
  | succ N ih =>
    by_cases heq : m = N + 1
    · subst heq
      rw [fgAdd_neg]
      exact ⟨fgZero hpos, by apply fgAb_ext <;> intro i <;> simp [fgNsmul, fgZero]⟩
    · have hmN : m ≤ N := by omega
      have h1 := ih hmN
      have h2 := hseq N
      have hdvd : ell ^ m ∣ ell ^ N := by
        have : N = m + (N - m) := by omega
        rw [this, Nat.pow_add]
        exact ⟨ell ^ (N - m), rfl⟩
      have h2' := fgMulSub_dvd hpos hdvd h2
      have hsum := fgMulSub_add hpos h2' h1
      have heq' : fgAdd hpos (fgAdd hpos (seq (N + 1)) (fgNeg hpos (seq N)))
          (fgAdd hpos (seq N) (fgNeg hpos (seq m))) =
          fgAdd hpos (seq (N + 1)) (fgNeg hpos (seq m)) := by
        rw [fgAdd_assoc, ← fgAdd_assoc hpos (fgNeg hpos (seq N)), fgNeg_add, fgZero_add]
      rw [heq'] at hsum
      exact hsum

lemma inCongLevel_exists_monodromy_cocycle (K : KummerSystem r hpos ell Gk Gl π)
    (N : Nat) (x : FGAb r ds) (hx : InCongLevel K N x) :
    ∃ f : Gl.Carrier → (K.torsMod N).ab.Carrier,
      IsCocycle (K.torsMod N) f ∧
      CohomEq (inflateMod π (K.torsMod N)) (K.kummer N x) (inflateCocycle π (K.torsMod N) f) := by
  rcases hx with ⟨c, hc, hv, hceq⟩
  have hiff := (part1 Gk Gl π (K.torsMod N)).2 c hc
  rcases hiff.mp hv with ⟨f, hf, rfl⟩
  exact ⟨f, hf, hceq⟩

lemma fgMulSub_of_ell_mul_in_ctors (ell : Nat) (hell : 2 ≤ ell)
    (Ctors : FGSubgroup r hpos)
    (hsep : ∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos)
    {b d c m : Nat} (hg : Nat.gcd d ell = 1)
    (hctors : ∀ x, fgMulSub hpos (ell ^ b * d) x → Ctors.mem x)
    {x : FGAb r ds}
    (hx_ctors : Ctors.mem x)
    (hx_mul : fgMulSub hpos (ell ^ (m + b + c)) (fgNsmul hpos (ell ^ c) x)) :
    fgMulSub hpos (ell ^ m) x := by
  rcases hx_mul with ⟨y, hy⟩
  have hpow : ell ^ (m + b + c) = ell ^ c * ell ^ (m + b) := by
    rw [Nat.pow_add, Nat.mul_comm]
  rw [hpow, fgNsmul_mul_left] at hy
  let w := fgAdd hpos x (fgNeg hpos (fgNsmul hpos (ell ^ (m + b)) y))
  have hw_kill : fgNsmul hpos (ell ^ c) w = fgZero hpos := by
    change fgNsmul hpos (ell ^ c) (fgAdd hpos x (fgNeg hpos (fgNsmul hpos (ell ^ (m + b)) y))) =
      fgZero hpos
    rw [fgNsmul_add_right, fgNsmul_neg_right, hy, fgAdd_neg]
  have hdw_ctors : Ctors.mem (fgNsmul hpos d w) := by
    change Ctors.mem (fgNsmul hpos d (fgAdd hpos x (fgNeg hpos (fgNsmul hpos (ell ^ (m + b)) y))))
    rw [fgNsmul_add_right, fgNsmul_neg_right]
    apply Ctors.add_mem
    · exact fgSubgroup_nsmul hpos Ctors d hx_ctors
    · apply Ctors.neg_mem
      apply hctors
      refine ⟨fgNsmul hpos (ell ^ m) y, ?_⟩
      rw [← fgNsmul_mul_left, ← fgNsmul_mul_left]
      congr 1
      rw [Nat.pow_add]
      calc
        d * (ell ^ m * ell ^ b) = (ell ^ m * ell ^ b) * d := Nat.mul_comm _ _
        _ = (ell ^ b * ell ^ m) * d := by rw [Nat.mul_comm (ell ^ m) (ell ^ b)]
        _ = ell ^ b * (ell ^ m * d) := Nat.mul_assoc _ _ _
        _ = ell ^ b * (d * ell ^ m) := by rw [Nat.mul_comm (ell ^ m) d]
        _ = ell ^ b * d * ell ^ m := (Nat.mul_assoc _ _ _).symm
  have hdw_kill : fgNsmul hpos (ell ^ c) (fgNsmul hpos d w) = fgZero hpos := by
    rw [← fgNsmul_mul_left, Nat.mul_comm (ell ^ c) d, fgNsmul_mul_left, hw_kill]
    apply fgAb_ext <;> intro i <;> simp [fgNsmul, fgZero]
  have hdw_zero : fgNsmul hpos d w = fgZero hpos :=
    hsep _ ⟨c, hdw_kill⟩ hdw_ctors
  have hg' : Nat.gcd d (ell ^ c) = 1 := gcd_pow_right_eq_one hg c
  have hw_zero : w = fgZero hpos :=
    gcd_one_cancel_zero hpos hg' hdw_zero hw_kill
  have hx_eq : x = fgNsmul hpos (ell ^ (m + b)) y :=
    (fgSub_eq_zero_iff hpos).mp hw_zero
  rw [hx_eq, Nat.pow_add, fgNsmul_mul_left]
  exact ⟨fgNsmul hpos (ell ^ b) y, rfl⟩

end KummerLemmas

section KonigLemma

def iterStepD {T : Nat → Type} (step : ∀ N, T (N + 1) → T N) (n : Nat) :
    ∀ d : Nat, T (n + d) → T n
  | 0, x => x
  | d + 1, x => iterStepD step n d (step (n + d) x)

lemma iterStepD_step {T : Nat → Type} (step : ∀ N, T (N + 1) → T N) (n d : Nat) :
    ∀ (x : T (n + (d + 1))),
      step n (iterStepD step (n + 1) d ((by omega : n + (d + 1) = (n + 1) + d) ▸ x)) =
        iterStepD step n (d + 1) x := by
  induction d with
  | zero =>
    intro x
    rfl
  | succ d ih =>
    intro x
    have hstep_cast : ∀ {a b : Nat} (hab : a = b) (z : T (a + 1)),
        step b ((by omega : a + 1 = b + 1) ▸ z) = hab ▸ step a z := by
      intro a b hab z; subst hab; rfl
    have hcast_eq : step ((n + 1) + d) ((by omega : n + (d + 2) = (n + 1) + (d + 1)) ▸ x) =
        (by omega : n + (d + 1) = (n + 1) + d) ▸ step (n + (d + 1)) x :=
      hstep_cast (by omega : n + (d + 1) = (n + 1) + d) x
    show step n (iterStepD step (n + 1) d
      (step ((n + 1) + d) ((by omega : n + (d + 2) = (n + 1) + (d + 1)) ▸ x))) =
      iterStepD step n (d + 1) (step (n + (d + 1)) x)
    rw [hcast_eq]
    exact ih (step (n + (d + 1)) x)

lemma list_pigeonhole {α : Type} (l : List α) (Q : Nat → α → Prop)
    (hanti : ∀ {M₁ M₂ x}, M₁ ≤ M₂ → Q M₂ x → Q M₁ x)
    (hex : ∀ M, ∃ x, x ∈ l ∧ Q M x) :
    ∃ x, x ∈ l ∧ ∀ M, Q M x := by
  induction l with
  | nil =>
    rcases hex 0 with ⟨_, hmem, _⟩
    cases hmem
  | cons a t ih =>
    by_cases ha : ∀ M, Q M a
    · exact ⟨a, List.Mem.head t, ha⟩
    · have hna : ∃ M₀, ¬ Q M₀ a := by
        apply Classical.byContradiction
        intro hno
        apply ha
        intro M
        apply Classical.byContradiction
        intro hn
        exact hno ⟨M, hn⟩
      rcases hna with ⟨M₀, hM₀⟩
      have hex' : ∀ M, ∃ x, x ∈ t ∧ Q M x := by
        intro M
        rcases hex (max M M₀) with ⟨x, hxmem, hxQ⟩
        cases hxmem with
        | head =>
          exfalso
          exact hM₀ (hanti (Nat.le_max_right M M₀) hxQ)
        | tail _ hxt =>
          exact ⟨x, hxt, hanti (Nat.le_max_left M M₀) hxQ⟩
      rcases ih hex' with ⟨x, hxt, hxall⟩
      exact ⟨x, List.Mem.tail a hxt, hxall⟩

lemma konig_projective {T : Nat → Type}
    (hfin : ∀ N, ∃ l : List (T N), ∀ x, x ∈ l)
    (step : ∀ N, T (N + 1) → T N)
    (P : ∀ N, T N → Prop)
    (hP_step : ∀ N x, P (N + 1) x → P N (step N x))
    (hP_ne : ∀ N, ∃ x, P N x) :
    ∃ s : ∀ N, T N, (∀ N, P N (s N)) ∧ (∀ N, step N (s (N + 1)) = s N) := by
  let InfDesc : ∀ n, T n → Prop := fun n x =>
    ∀ M, ∃ d : Nat, M ≤ d ∧ ∃ y : T (n + d), P (n + d) y ∧ iterStepD step n d y = x
  have hP_of_iter : ∀ n d (y : T (n + d)), P (n + d) y → P n (iterStepD step n d y) := by
    intro n d
    induction d with
    | zero => intro y hy; exact hy
    | succ d ih =>
      intro y hy
      exact ih (step (n + d) y) (hP_step (n + d) y hy)
  have hP_of_inf : ∀ n x, InfDesc n x → P n x := by
    intro n x hinf
    rcases hinf 0 with ⟨d, _, y, hy, heq⟩
    rw [← heq]
    exact hP_of_iter n d y hy
  have hP_cast : ∀ {a b : Nat} (hab : a = b) (z : T a), P a z → P b (hab ▸ z) := by
    intro a b hab z hz; subst hab; exact hz
  have hbase : ∃ x : T 0, InfDesc 0 x := by
    rcases hfin 0 with ⟨l, hl⟩
    let Q : Nat → T 0 → Prop := fun M x =>
      ∃ d : Nat, M ≤ d ∧ ∃ y : T (0 + d), P (0 + d) y ∧ iterStepD step 0 d y = x
    have hanti : ∀ {M₁ M₂ x}, M₁ ≤ M₂ → Q M₂ x → Q M₁ x := by
      rintro M₁ M₂ x hle ⟨d, hMd, y, hy, heq⟩
      exact ⟨d, Nat.le_trans hle hMd, y, hy, heq⟩
    have hex : ∀ M, ∃ x, x ∈ l ∧ Q M x := by
      intro M
      rcases hP_ne (0 + M) with ⟨y, hy⟩
      exact ⟨iterStepD step 0 M y, hl _, M, Nat.le_refl M, y, hy, rfl⟩
    rcases list_pigeonhole l Q hanti hex with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  have hnext : ∀ n (x : T n), InfDesc n x → ∃ y : T (n + 1), step n y = x ∧ InfDesc (n + 1) y := by
    intro n x hinf
    rcases hfin (n + 1) with ⟨l, hl⟩
    let Q : Nat → T (n + 1) → Prop := fun M y =>
      step n y = x ∧ ∃ d : Nat, M ≤ d ∧
        ∃ z : T ((n + 1) + d), P ((n + 1) + d) z ∧ iterStepD step (n + 1) d z = y
    have hanti : ∀ {M₁ M₂ y}, M₁ ≤ M₂ → Q M₂ y → Q M₁ y := by
      rintro M₁ M₂ y hle ⟨hs, d, hMd, z, hz, heq⟩
      exact ⟨hs, d, Nat.le_trans hle hMd, z, hz, heq⟩
    have hex : ∀ M, ∃ y, y ∈ l ∧ Q M y := by
      intro M
      rcases hinf (M + 1) with ⟨d, hMd, z, hz, heq⟩
      cases d with
      | zero => omega
      | succ d' =>
        let z' : T ((n + 1) + d') := (by omega : n + (d' + 1) = (n + 1) + d') ▸ z
        let y : T (n + 1) := iterStepD step (n + 1) d' z'
        refine ⟨y, hl y, ?_, d', by omega, z', hP_cast _ z hz, rfl⟩
        show step n (iterStepD step (n + 1) d' ((by omega : n + (d' + 1) = (n + 1) + d') ▸ z)) = x
        rw [iterStepD_step step n d' z, heq]
    rcases list_pigeonhole l Q hanti hex with ⟨y, _, hy⟩
    refine ⟨y, (hy 0).1, fun M => (hy M).2⟩
  let seq : ∀ n, { x : T n // InfDesc n x } :=
    Nat.rec ⟨Classical.choose hbase, Classical.choose_spec hbase⟩
      (fun n prev =>
        let h := hnext n prev.val prev.property
        ⟨Classical.choose h, (Classical.choose_spec h).2⟩)
  refine ⟨fun n => (seq n).val, fun n => hP_of_inf n _ (seq n).property, fun n => ?_⟩
  exact (Classical.choose_spec (hnext n (seq n).val (seq n).property)).1

def liftFin (n : Nat) (x : Fin n) : Fin (n + 1) :=
  ⟨x.val, Nat.lt_trans x.isLt (Nat.lt_succ_self n)⟩

def allFinList : ∀ n : Nat, List (Fin n)
  | 0 => []
  | n + 1 => ⟨n, Nat.lt_succ_self n⟩ :: (allFinList n).map (liftFin n)

lemma mem_allFinList (n : Nat) (x : Fin n) : x ∈ allFinList n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ x.isLt)
  | succ n ih =>
    by_cases heq : x.val = n
    · have : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
      rw [this]
      exact List.Mem.head _
    · have hlt : x.val < n := by omega
      have hmem := ih ⟨x.val, hlt⟩
      have heq' : x = liftFin n ⟨x.val, hlt⟩ := Fin.ext rfl
      rw [heq']
      exact List.Mem.tail _ (List.mem_map_of_mem (f := liftFin n) hmem)

def allPiList : ∀ (k : Nat) (B : Fin k → Nat), List ((i : Fin k) → Fin (B i))
  | 0, _ => [fun i => False.elim (Nat.not_lt_zero _ i.isLt)]
  | k + 1, B =>
    let rest := allPiList k (fun i => B ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)
    (allFinList (B ⟨k, Nat.lt_succ_self k⟩)).flatMap fun a =>
      rest.map fun f => fun i : Fin (k + 1) =>
        if h : i.val < k then f ⟨i.val, h⟩
        else
          have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          heq ▸ a

lemma mem_allPiList : ∀ (k : Nat) (B : Fin k → Nat) (g : (i : Fin k) → Fin (B i)),
    g ∈ allPiList k B := by
  intro k
  induction k with
  | zero =>
    intro B g
    have : g = fun i => False.elim (Nat.not_lt_zero _ i.isLt) := by
      funext i
      exact False.elim (Nat.not_lt_zero _ i.isLt)
    rw [this]
    exact List.Mem.head _
  | succ k ih =>
    intro B g
    let a : Fin (B ⟨k, Nat.lt_succ_self k⟩) := g ⟨k, Nat.lt_succ_self k⟩
    let f : (i : Fin k) → Fin (B ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) :=
      fun i => g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩
    have ha : a ∈ allFinList (B ⟨k, Nat.lt_succ_self k⟩) := mem_allFinList _ a
    have hf : f ∈ allPiList k (fun i => B ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) :=
      ih _ f
    have hgeq : g = (fun i : Fin (k + 1) =>
        if h : i.val < k then f ⟨i.val, h⟩
        else
          have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          heq ▸ a) := by
      funext i
      by_cases h : i.val < k
      · simp [h, f]
      · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        subst heq
        simp [a]
    rw [hgeq]
    unfold allPiList
    rw [List.mem_flatMap]
    exact ⟨a, ha, List.mem_map_of_mem hf⟩

abbrev FGQuot (r : Nat) (ds : List Nat) (ell N : Nat) : Type :=
  (Fin r → Fin (ell ^ N)) × ((j : Fin ds.length) → Fin (ds.get j))

lemma allFGQuotList (r : Nat) (ds : List Nat) (ell N : Nat) :
    ∃ l : List (FGQuot r ds ell N), ∀ q, q ∈ l := by
  let l1 := allPiList r (fun _ => ell ^ N)
  let l2 := allPiList ds.length (fun j => ds.get j)
  refine ⟨l1.flatMap (fun a => l2.map (fun b => (a, b))), ?_⟩
  rintro ⟨a, b⟩
  rw [List.mem_flatMap]
  exact ⟨a, mem_allPiList _ _ a, List.mem_map_of_mem (mem_allPiList _ _ b)⟩

def fgProj {r : Nat} {ds : List Nat} {ell : Nat} (hell : 2 ≤ ell) (N : Nat)
    (x : FGAb r ds) : FGQuot r ds ell N :=
  (fun i =>
    ⟨(x.1 i % (ell ^ N : Int)).toNat, by
      have hp : (0 : Int) < (ell ^ N : Int) := by exact_mod_cast nat_pow_pos hell N
      have hnn : 0 ≤ x.1 i % (ell ^ N : Int) := Int.emod_nonneg _ (Int.ne_of_gt hp)
      have hlt : x.1 i % (ell ^ N : Int) < (ell ^ N : Int) := Int.emod_lt_of_pos _ hp
      exact (Int.toNat_lt hnn).mpr hlt⟩,
   x.2)

def fgStep {r : Nat} {ds : List Nat} {ell : Nat} (hell : 2 ≤ ell) (N : Nat)
    (q : FGQuot r ds ell (N + 1)) : FGQuot r ds ell N :=
  (fun i => ⟨(q.1 i).val % ell ^ N, Nat.mod_lt _ (nat_pow_pos hell N)⟩, q.2)

lemma fgStep_proj {r : Nat} {ds : List Nat} {ell : Nat} (hell : 2 ≤ ell) (N : Nat)
    (x : FGAb r ds) :
    fgStep hell N (fgProj hell (N + 1) x) = fgProj hell N x := by
  cases x with
  | mk x1 x2 =>
    apply Prod.ext
    · funext i
      apply Fin.ext
      have hpow_pos : (0 : Int) < (ell ^ N : Int) := by exact_mod_cast nat_pow_pos hell N
      have hpow1_pos : (0 : Int) < (ell ^ (N + 1) : Int) := by exact_mod_cast nat_pow_pos hell (N + 1)
      have hnn1 : 0 ≤ x1 i % (ell ^ (N + 1) : Int) := Int.emod_nonneg _ (Int.ne_of_gt hpow1_pos)
      have hnn : 0 ≤ x1 i % (ell ^ N : Int) := Int.emod_nonneg _ (Int.ne_of_gt hpow_pos)
      have hmod : (x1 i % (ell ^ (N + 1) : Int)) % (ell ^ N : Int) = x1 i % (ell ^ N : Int) := by
        have hdvd : (ell ^ N : Int) ∣ (ell ^ (N + 1) : Int) := by
          rw [Int.pow_succ]
          exact ⟨ell, rfl⟩
        rcases hdvd with ⟨k, hk⟩
        have hdiv : (ell ^ (N + 1) : Int) * (x1 i / (ell ^ (N + 1) : Int)) +
            x1 i % (ell ^ (N + 1) : Int) = x1 i := by
          rw [Int.emod_def]; omega
        have heq : x1 i = (ell ^ N : Int) * (k * (x1 i / (ell ^ (N + 1) : Int))) +
            x1 i % (ell ^ (N + 1) : Int) := by
          calc
            x1 i = (ell ^ (N + 1) : Int) * (x1 i / (ell ^ (N + 1) : Int)) +
                x1 i % (ell ^ (N + 1) : Int) := hdiv.symm
            _ = (ell ^ N : Int) * k * (x1 i / (ell ^ (N + 1) : Int)) +
                x1 i % (ell ^ (N + 1) : Int) := by rw [hk]
            _ = (ell ^ N : Int) * (k * (x1 i / (ell ^ (N + 1) : Int))) +
                x1 i % (ell ^ (N + 1) : Int) := by rw [Int.mul_assoc]
        have h' := congrArg (fun t => t % (ell ^ N : Int)) heq
        rw [Int.add_emod, Int.mul_emod_right, Int.zero_add, Int.emod_emod] at h'
        exact h'.symm
      change (x1 i % (ell ^ (N + 1) : Int)).toNat % ell ^ N = (x1 i % (ell ^ N : Int)).toNat
      have hcast : (((x1 i % (ell ^ (N + 1) : Int)).toNat % ell ^ N : Nat) : Int) =
          ((x1 i % (ell ^ N : Int)).toNat : Int) := by
        rw [Int.natCast_emod, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn]
        push_cast
        exact hmod
      exact Int.ofNat.inj hcast
    · rfl

lemma fgProj_eq_of_level_eq {r : Nat} {ds : List Nat} {ell : Nat} (hell : 2 ≤ ell)
    {n₁ n₂ : Nat} (hn : n₁ = n₂) {x y : FGAb r ds}
    (h : fgProj hell n₁ x = fgProj hell n₁ y) :
    fgProj hell n₂ x = fgProj hell n₂ y := by
  subst hn
  exact h

lemma fgMulSub_of_proj_eq {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    {ell : Nat} (hell : 2 ≤ ell) (N : Nat) {x y : FGAb r ds}
    (heq : fgProj hell N x = fgProj hell N y) :
    fgMulSub hpos (ell ^ N) (fgAdd hpos x (fgNeg hpos y)) := by
  have h1 : ∀ i, x.1 i % (ell ^ N : Int) = y.1 i % (ell ^ N : Int) := by
    intro i
    have hi := congrArg (fun q => (q.1 i).val) heq
    have hpow_pos : (0 : Int) < (ell ^ N : Int) := by exact_mod_cast nat_pow_pos hell N
    have hnnx : 0 ≤ x.1 i % (ell ^ N : Int) := Int.emod_nonneg _ (Int.ne_of_gt hpow_pos)
    have hnny : 0 ≤ y.1 i % (ell ^ N : Int) := Int.emod_nonneg _ (Int.ne_of_gt hpow_pos)
    change (x.1 i % (ell ^ N : Int)).toNat = (y.1 i % (ell ^ N : Int)).toNat at hi
    omega
  have h2 : ∀ j, x.2 j = y.2 j := fun j => congrArg (fun q => q.2 j) heq
  refine ⟨(fun i => (x.1 i - y.1 i) / (ell ^ N : Int), fun j => ⟨0, hpos j⟩), ?_⟩
  apply fgAb_ext
  · intro i
    simp only [fgAdd, fgNeg, fgNsmul]
    have hdiv : (ell ^ N : Int) * (x.1 i / (ell ^ N : Int)) + x.1 i % (ell ^ N : Int) = x.1 i := by
      rw [Int.emod_def]; omega
    have hdivy : (ell ^ N : Int) * (y.1 i / (ell ^ N : Int)) + y.1 i % (ell ^ N : Int) = y.1 i := by
      rw [Int.emod_def]; omega
    have hsub : x.1 i - y.1 i = (ell ^ N : Int) * (x.1 i / (ell ^ N : Int) - y.1 i / (ell ^ N : Int)) := by
      have hi := h1 i
      rw [Int.mul_sub]
      omega
    have hrem : (x.1 i - y.1 i) % (ell ^ N : Int) = 0 := by
      rw [hsub, Int.mul_emod_right]
    have hdm : (ell ^ N : Int) * ((x.1 i - y.1 i) / (ell ^ N : Int)) +
        (x.1 i - y.1 i) % (ell ^ N : Int) = x.1 i - y.1 i := by
      rw [Int.emod_def]; omega
    rw [hrem, Int.add_zero] at hdm
    push_cast
    omega
  · intro j
    simp only [fgAdd, fgNeg, fgNsmul, Nat.mul_zero, Nat.zero_mod]
    rw [h2 j, Nat.add_mod_mod, Nat.add_comm]
    have hle : (y.2 j).val ≤ ds.get j := Nat.le_of_lt (y.2 j).isLt
    rw [Nat.sub_add_cancel hle, Nat.mod_self]

end KonigLemma

end OMA.P_mo_356334

theorem OMA.solution : type_of% @OMA.S_mo_356334.main := by
  refine ⟨OMA.P_mo_356334.part1, OMA.P_mo_356334.part2, ?_, ?_, ?_⟩
  · -- Part (3): H¹(G_k, V_ℓ) = 0 implies rank r = 0
    intro r ds hpos ell hell Gk Gl π K htor
    cases r with
    | zero => rfl
    | succ r' =>
      exfalso
      let x0 : FGAb (r' + 1) ds := (fun _ => 1, fun j => ⟨0, hpos j⟩)
      have hseq : IsEllAdicElem hpos ell (fun _ => x0) := by
        intro N
        rw [OMA.P_mo_356334.fgAdd_neg]
        exact ⟨fgZero hpos, by apply OMA.P_mo_356334.fgAb_ext <;> intro i <;> simp [fgNsmul, fgZero]⟩
      rcases htor (fun _ => x0) hseq with ⟨e, he⟩
      have hcob := he (e + 1)
      have hcohom : CohomEq (inflateMod π (K.torsMod (e + 1)))
          (K.kummer (e + 1) (fgNsmul hpos (ell ^ e) x0))
          (fun _ => (K.torsMod (e + 1)).ab.zero) := by
        apply OMA.P_mo_356334.cohomEq_trans
          (OMA.P_mo_356334.kummer_cohom_nsmul K (e + 1) (ell ^ e) x0)
        exact (OMA.P_mo_356334.cohomEq_zero_iff_coboundary _ _).mpr hcob
      have hmul : fgMulSub hpos (ell ^ (e + 1)) (fgNsmul hpos (ell ^ e) x0) :=
        (K.kummer_ker (e + 1) _).mp hcohom
      rcases hmul with ⟨y, hy⟩
      have hi := congrArg (fun z => z.1 ⟨0, Nat.succ_pos r'⟩) hy
      simp only [fgNsmul, x0, Int.mul_one] at hi
      have hpow_pos : (0 : Int) < (ell ^ e : Int) := by
        exact_mod_cast OMA.P_mo_356334.nat_pow_pos hell e
      rw [Nat.pow_succ] at hi
      push_cast at hi
      rw [Int.mul_assoc] at hi
      have hi' : (ell ^ e : Int) * 1 = (ell ^ e : Int) * ((ell : Int) * y.1 ⟨0, Nat.succ_pos r'⟩) := by
        rw [Int.mul_one]
        exact hi
      have h1 : (1 : Int) = (ell : Int) * y.1 ⟨0, Nat.succ_pos r'⟩ :=
        Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hpow_pos) hi'
      have hy_cases : y.1 ⟨0, Nat.succ_pos r'⟩ ≤ 0 ∨ 1 ≤ y.1 ⟨0, Nat.succ_pos r'⟩ := by omega
      rcases hy_cases with hle | hge
      · have : (ell : Int) * y.1 ⟨0, Nat.succ_pos r'⟩ ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
        omega
      · have : (ell : Int) * 1 ≤ (ell : Int) * y.1 ⟨0, Nat.succ_pos r'⟩ :=
          Int.mul_le_mul_of_nonneg_left hge (by omega)
        omega
  · -- Part (4): Tate-Serre ℓ-primary congruence theorem
    intro r ds hpos ell hell Gk Gl π K Ctors hfin hsep
    have part4a : H1MonodromyTorsion K →
        ∀ seq, IsEllAdicElem hpos ell seq →
          (∀ N, InCongLevel K N (seq N) ∧ Ctors.mem (seq N)) →
          EllAdicEq hpos ell seq (fun _ => fgZero hpos) := by
      intro hmon seq hseq hmem
      have hf_ex : ∀ N, ∃ f : Gl.Carrier → (K.torsMod N).ab.Carrier,
          IsCocycle (K.torsMod N) f ∧
          CohomEq (inflateMod π (K.torsMod N))
            (K.kummer N (seq N)) (inflateCocycle π (K.torsMod N) f) :=
        fun N => OMA.P_mo_356334.inCongLevel_exists_monodromy_cocycle K N (seq N) (hmem N).1
      let f : ∀ N, Gl.Carrier → (K.torsMod N).ab.Carrier := fun N => Classical.choose (hf_ex N)
      have hf_coc : ∀ N, IsCocycle (K.torsMod N) (f N) := fun N => (Classical.choose_spec (hf_ex N)).1
      have hf_ceq : ∀ N, CohomEq (inflateMod π (K.torsMod N))
          (K.kummer N (seq N)) (inflateCocycle π (K.torsMod N) (f N)) :=
        fun N => (Classical.choose_spec (hf_ex N)).2
      have hf_compat : ∀ N, CohomEq (K.torsMod N)
          (fun q => (K.proj N).toFun (f (N + 1) q)) (f N) := by
        intro N
        apply (OMA.P_mo_356334.part1 Gk Gl π (K.torsMod N)).1
        · exact OMA.P_mo_356334.isCocycle_map_hom (K.proj N) (hf_coc (N + 1))
        · exact hf_coc N
        · let pInfl : GModHom (inflateMod π (K.torsMod (N + 1))) (inflateMod π (K.torsMod N)) := {
            toFun := (K.proj N).toFun
            map_add := (K.proj N).map_add
            map_act := fun g z => (K.proj N).map_act (π.toFun g) z
          }
          have h1 : CohomEq (inflateMod π (K.torsMod N))
              (inflateCocycle π (K.torsMod N) (fun q => (K.proj N).toFun (f (N + 1) q)))
              (fun g => (K.proj N).toFun (K.kummer (N + 1) (seq (N + 1)) g)) :=
            OMA.P_mo_356334.cohomEq_map_hom pInfl (OMA.P_mo_356334.cohomEq_symm (hf_ceq (N + 1)))
          have h2 := K.kummer_compat N (seq (N + 1))
          have h3 := OMA.P_mo_356334.kummer_cohom_congr K N (hseq N)
          have h4 := hf_ceq N
          exact OMA.P_mo_356334.cohomEq_trans h1
            (OMA.P_mo_356334.cohomEq_trans h2 (OMA.P_mo_356334.cohomEq_trans h3 h4))
      rcases hmon f hf_coc hf_compat with ⟨e, he⟩
      rcases hfin with ⟨mfin, hmfin_pos, hmfin_sub⟩
      rcases OMA.P_mo_356334.exists_pow_mul_coprime_dvd ell hell mfin hmfin_pos with
        ⟨b, d, hgd, hdvd⟩
      have hctors : ∀ x, fgMulSub hpos (ell ^ b * d) x → Ctors.mem x :=
        fun x hx => hmfin_sub x (OMA.P_mo_356334.fgMulSub_dvd hpos hdvd hx)
      intro m
      let N := m + b + e
      have hcob_infl : IsCoboundary (inflateMod π (K.torsMod N))
          (inflateCocycle π (K.torsMod N) (mapNsmul (K.torsMod N) (ell ^ e) (f N))) :=
        OMA.P_mo_356334.isCoboundary_inflate_of_isCoboundary π (K.torsMod N) (he N)
      have hcohom : CohomEq (inflateMod π (K.torsMod N))
          (K.kummer N (fgNsmul hpos (ell ^ e) (seq N)))
          (fun _ => (K.torsMod N).ab.zero) := by
        apply OMA.P_mo_356334.cohomEq_trans
          (OMA.P_mo_356334.kummer_cohom_nsmul K N (ell ^ e) (seq N))
        apply OMA.P_mo_356334.cohomEq_trans
          (OMA.P_mo_356334.cohomEq_nsmul (ell ^ e) (hf_ceq N))
        exact (OMA.P_mo_356334.cohomEq_zero_iff_coboundary _ _).mpr hcob_infl
      have hmul_N : fgMulSub hpos (ell ^ (m + b + e)) (fgNsmul hpos (ell ^ e) (seq N)) :=
        (K.kummer_ker N _).mp hcohom
      have hseqN_m : fgMulSub hpos (ell ^ m) (seq N) :=
        OMA.P_mo_356334.fgMulSub_of_ell_mul_in_ctors ell hell Ctors hsep hgd hctors
          (hmem N).2 hmul_N
      have hdiff : fgMulSub hpos (ell ^ m) (fgAdd hpos (seq N) (fgNeg hpos (seq m))) :=
        OMA.P_mo_356334.ellAdic_le hseq (by omega : m ≤ N)
      have hseqm_m : fgMulSub hpos (ell ^ m) (seq m) := by
        have hsum := OMA.P_mo_356334.fgMulSub_add hpos hseqN_m
          (OMA.P_mo_356334.fgMulSub_neg hpos hdiff)
        have heq_sub : fgAdd hpos (seq N) (fgNeg hpos (fgAdd hpos (seq N) (fgNeg hpos (seq m)))) =
            seq m := by
          let d := fgAdd hpos (seq N) (fgNeg hpos (seq m))
          apply OMA.P_mo_356334.fgAdd_left_cancel hpos (x := d)
          have hl : fgAdd hpos d (fgAdd hpos (seq N) (fgNeg hpos d)) = seq N := by
            rw [OMA.P_mo_356334.fgAdd_comm hpos (seq N) (fgNeg hpos d),
              ← OMA.P_mo_356334.fgAdd_assoc hpos d, OMA.P_mo_356334.fgAdd_neg,
              OMA.P_mo_356334.fgZero_add]
          have hr : fgAdd hpos d (seq m) = seq N := by
            change fgAdd hpos (fgAdd hpos (seq N) (fgNeg hpos (seq m))) (seq m) = seq N
            rw [OMA.P_mo_356334.fgAdd_assoc, OMA.P_mo_356334.fgNeg_add,
              OMA.P_mo_356334.fgAdd_zero]
          exact hl.trans hr.symm
        have hneg := OMA.P_mo_356334.fgMulSub_neg hpos hsum
        rw [heq_sub] at hsum
        exact hsum
      have hneg0 : fgNeg hpos (fgZero (r := r) hpos) = fgZero (r := r) hpos := by
        have h := OMA.P_mo_356334.fgNeg_add hpos (fgZero (r := r) hpos)
        rwa [OMA.P_mo_356334.fgAdd_zero] at h
      rw [hneg0, OMA.P_mo_356334.fgAdd_zero]
      exact hseqm_m
    constructor
    · intro hmon
      refine ⟨part4a hmon, ?_⟩
      -- Part (4b): König's lemma
      intro m
      apply Classical.byContradiction
      intro hno
      have hbad : ∀ N, m ≤ N →
          ∃ x, InCongLevel K N x ∧ Ctors.mem x ∧ ¬ fgMulSub hpos (ell ^ m) x := by
        intro N hle
        apply Classical.byContradiction
        intro hnoN
        apply hno
        refine ⟨N, hle, fun x hxc hxct => ?_⟩
        apply Classical.byContradiction
        intro hnm
        exact hnoN ⟨x, hxc, hxct, hnm⟩
      let T : Nat → Type := fun k => OMA.P_mo_356334.FGQuot r ds ell (m + k)
      let P : ∀ k, T k → Prop := fun k q =>
        ∃ x, OMA.P_mo_356334.fgProj hell (m + k) x = q ∧
          InCongLevel K (m + k) x ∧ Ctors.mem x ∧ ¬ fgMulSub hpos (ell ^ m) x
      let step : ∀ k, T (k + 1) → T k := fun k q =>
        OMA.P_mo_356334.fgStep hell (m + k) q
      have hP_step : ∀ k q, P (k + 1) q → P k (step k q) := by
        rintro k q ⟨x, rfl, hxc, hxct, hnm⟩
        refine ⟨x, ?_, OMA.P_mo_356334.inCongLevel_step K (m + k) hxc, hxct, hnm⟩
        exact (OMA.P_mo_356334.fgStep_proj hell (m + k) x).symm
      have hP_ne : ∀ k, ∃ q, P k q := by
        intro k
        rcases hbad (m + k) (Nat.le_add_right m k) with ⟨x, hxc, hxct, hnm⟩
        exact ⟨OMA.P_mo_356334.fgProj hell (m + k) x, x, rfl, hxc, hxct, hnm⟩
      rcases OMA.P_mo_356334.konig_projective
          (fun k => OMA.P_mo_356334.allFGQuotList r ds ell (m + k))
          step P hP_step hP_ne with ⟨s, hsP, hsstep⟩
      let pick : Nat → FGAb r ds := fun k => Classical.choose (hsP k)
      have hpick : ∀ k, OMA.P_mo_356334.fgProj hell (m + k) (pick k) = s k ∧
          InCongLevel K (m + k) (pick k) ∧ Ctors.mem (pick k) ∧
          ¬ fgMulSub hpos (ell ^ m) (pick k) := fun k => Classical.choose_spec (hsP k)
      let seq : Nat → FGAb r ds := fun N =>
        if N < m then pick 0 else pick (N - m)
      have hseq_adic : IsEllAdicElem hpos ell seq := by
        intro N
        by_cases hlt : N + 1 < m
        · have hN : N < m := by omega
          simp only [seq, hlt, hN, ↓reduceIte]
          rw [OMA.P_mo_356334.fgAdd_neg]
          exact ⟨fgZero hpos, by apply OMA.P_mo_356334.fgAb_ext <;> intro i <;> simp [fgNsmul, fgZero]⟩
        · by_cases heq : N + 1 = m
          · have hN : N < m := by omega
            have h0 : N + 1 - m = 0 := by omega
            simp only [seq, hlt, hN, h0, ↓reduceIte]
            rw [OMA.P_mo_356334.fgAdd_neg]
            exact ⟨fgZero hpos, by apply OMA.P_mo_356334.fgAb_ext <;> intro i <;> simp [fgNsmul, fgZero]⟩
          · have hN : ¬ N < m := by omega
            have hidx : N + 1 - m = (N - m) + 1 := by omega
            have hmN : m + (N - m) = N := by omega
            simp only [seq, hlt, hN, hidx, ↓reduceIte]
            apply OMA.P_mo_356334.fgMulSub_of_proj_eq hpos hell N
            have hproj_succ := (hpick ((N - m) + 1)).1
            have hproj_curr := (hpick (N - m)).1
            have hstep_eq : OMA.P_mo_356334.fgProj hell (m + (N - m)) (pick ((N - m) + 1)) =
                s (N - m) := by
              rw [← OMA.P_mo_356334.fgStep_proj hell (m + (N - m)) (pick ((N - m) + 1))]
              have hst := hsstep (N - m)
              rw [← hst]
              congr 1
            exact OMA.P_mo_356334.fgProj_eq_of_level_eq hell hmN (by rw [hstep_eq, hproj_curr])
      have hseq_mem : ∀ N, InCongLevel K N (seq N) ∧ Ctors.mem (seq N) := by
        intro N
        by_cases hlt : N < m
        · simp only [seq, hlt, ↓reduceIte]
          exact ⟨OMA.P_mo_356334.inCongLevel_le K (by omega : N ≤ m + 0) (hpick 0).2.1,
            (hpick 0).2.2.1⟩
        · simp only [seq, hlt, ↓reduceIte]
          have hmN : m + (N - m) = N := by omega
          have h1 := (hpick (N - m)).2.1
          rw [hmN] at h1
          exact ⟨h1, (hpick (N - m)).2.2.1⟩
      have heq0 := part4a hmon seq hseq_adic hseq_mem m
      have hneg0 : fgNeg hpos (fgZero (r := r) hpos) = fgZero (r := r) hpos := by
        have h := OMA.P_mo_356334.fgNeg_add hpos (fgZero (r := r) hpos)
        rwa [OMA.P_mo_356334.fgAdd_zero] at h
      rw [hneg0, OMA.P_mo_356334.fgAdd_zero] at heq0
      have hseqm : seq m = pick 0 := by simp [seq]
      rw [hseqm] at heq0
      exact (hpick 0).2.2.2 heq0
    · -- Part (4c): Effective bound
      intro c b d hgd hctors hkill m x hxc hxct
      rcases OMA.P_mo_356334.inCongLevel_exists_monodromy_cocycle K (m + b + c) x hxc with
        ⟨f, hf_coc, hf_ceq⟩
      have hcob_infl : IsCoboundary (inflateMod π (K.torsMod (m + b + c)))
          (inflateCocycle π (K.torsMod (m + b + c))
            (mapNsmul (K.torsMod (m + b + c)) (ell ^ c) f)) :=
        OMA.P_mo_356334.isCoboundary_inflate_of_isCoboundary π _ (hkill _ f hf_coc)
      have hcohom : CohomEq (inflateMod π (K.torsMod (m + b + c)))
          (K.kummer (m + b + c) (fgNsmul hpos (ell ^ c) x))
          (fun _ => (K.torsMod (m + b + c)).ab.zero) := by
        apply OMA.P_mo_356334.cohomEq_trans
          (OMA.P_mo_356334.kummer_cohom_nsmul K (m + b + c) (ell ^ c) x)
        apply OMA.P_mo_356334.cohomEq_trans
          (OMA.P_mo_356334.cohomEq_nsmul (ell ^ c) hf_ceq)
        exact (OMA.P_mo_356334.cohomEq_zero_iff_coboundary _ _).mpr hcob_infl
      have hmul : fgMulSub hpos (ell ^ (m + b + c)) (fgNsmul hpos (ell ^ c) x) :=
        (K.kummer_ker (m + b + c) _).mp hcohom
      exact OMA.P_mo_356334.fgMulSub_of_ell_mul_in_ctors ell hell Ctors hsep hgd hctors
        hxct hmul
  · -- Part (5): Global profinite = congruence topology
    intro r ds hpos Cong hfin_cong hinter hprime U
    have hmul_cong : ∀ m : Nat, 1 ≤ m → ∃ C, Cong C ∧ ∀ x, C.mem x → fgMulSub hpos m x := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm
        by_cases h1 : m = 1
        · subst h1
          have h2prime : IsPrime 2 := ⟨Nat.le_refl 2, fun a b hab => by
            cases a with
            | zero => simp at hab
            | succ a' =>
              cases b with
              | zero => simp at hab
              | succ b' =>
                cases a' with
                | zero => exact Or.inl rfl
                | succ a'' =>
                  cases b' with
                  | zero => exact Or.inr rfl
                  | succ b'' =>
                    have hmul4 : 4 ≤ (a'' + 2) * (b'' + 2) :=
                      Nat.mul_le_mul (by omega : 2 ≤ a'' + 2) (by omega : 2 ≤ b'' + 2)
                    have hab' : 2 = (a'' + 2) * (b'' + 2) := hab
                    omega⟩
          rcases hprime 2 0 h2prime with ⟨C, hC, _⟩
          exact ⟨C, hC, fun x _ => ⟨x, (OMA.P_mo_356334.fgNsmul_one_left hpos x).symm⟩⟩
        · have hm2 : 2 ≤ m := by omega
          rcases OMA.P_mo_356334.exists_prime_dvd m hm2 with ⟨p, hp, hpm⟩
          rcases OMA.P_mo_356334.split_prime_pow p hp m hm with ⟨e, m', hm'_pos, hnd, heq⟩
          have he_pos : 1 ≤ e := by
            cases e with
            | zero =>
              exfalso
              simp at heq
              subst heq
              exact hnd hpm
            | succ k => omega
          have hm'_lt : m' < m := by
            have hpe_ge2 : 2 ≤ p ^ e := by
              have hp_le : p ≤ p ^ e := by
                have hpow_ge : ∀ k, 1 ≤ p ^ k := fun k => OMA.P_mo_356334.nat_pow_pos hp.1 k
                cases e with
                | zero => omega
                | succ k =>
                  rw [Nat.pow_succ]
                  have h1 : 1 * p ≤ p ^ k * p := Nat.mul_le_mul_right p (hpow_ge k)
                  rwa [Nat.one_mul] at h1
              exact Nat.le_trans hp.1 hp_le
            have : m' * 2 ≤ m' * p ^ e := Nat.mul_le_mul_left m' hpe_ge2
            rw [Nat.mul_comm m' (p ^ e)] at this
            omega
          rcases hprime p e hp with ⟨C1, hC1, h1sub⟩
          rcases ih m' hm'_lt hm'_pos with ⟨C2, hC2, h2sub⟩
          rcases hinter C1 C2 hC1 hC2 with ⟨C3, hC3, h3sub⟩
          refine ⟨C3, hC3, fun x hx => ?_⟩
          rcases h3sub x hx with ⟨hx1, hx2⟩
          have hg1 : Nat.gcd p m' = 1 := OMA.P_mo_356334.isPrime_coprime_of_not_dvd hp hnd
          have hg : Nat.gcd (p ^ e) m' = 1 := by
            rw [Nat.gcd_comm]
            exact OMA.P_mo_356334.gcd_pow_right_eq_one (by rw [Nat.gcd_comm]; exact hg1) e
          rw [heq]
          exact OMA.P_mo_356334.gcd_one_mul_sub hpos hg (h1sub x hx1) (h2sub x hx2)
    constructor
    · rintro ⟨m, hm_pos, hm_sub⟩
      rcases hmul_cong m hm_pos with ⟨C, hC, hC_sub⟩
      exact ⟨C, hC, fun x hx => hm_sub x (hC_sub x hx)⟩
    · rintro ⟨C, hC, hC_sub⟩
      rcases hfin_cong C hC with ⟨m, hm_pos, hm_sub⟩
      exact ⟨m, hm_pos, fun x hx => hC_sub x (hm_sub x hx)⟩
