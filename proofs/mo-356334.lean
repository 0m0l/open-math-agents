import OMAStatements.S_mo_356334
import Mathlib

-- Problem: mo-356334
-- Upstream: https://mathoverflow.net/questions/356334
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P356334
open OMA.S_mo_356334

instance acg (M : AbGrp) : AddCommGroup M.Carrier where
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := fun a => (M.add_comm a M.zero).trans (M.zero_add a)
  add_comm := M.add_comm
  neg_add_cancel := M.neg_add
  nsmul := abNsmul M
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := abZsmul M
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

def actH {G : Grp} (M : GMod G) (g : G.Carrier) : M.ab.Carrier →+ M.ab.Carrier :=
  AddMonoidHom.mk' (M.act g) (M.act_add g)

def homH {G : Grp} {M N : GMod G} (f : GModHom M N) : M.ab.Carrier →+ N.ab.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

theorem coc_iff {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier) :
    IsCocycle M c ↔ ∀ g h, c (G.mul g h) = c g + actH M g (c h) := Iff.rfl

theorem cob_iff {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier) :
    IsCoboundary M c ↔ ∃ m, ∀ g, c g = actH M g m + -m := Iff.rfl

def B {G : Grp} (M : GMod G) : AddSubgroup (G.Carrier → M.ab.Carrier) where
  carrier := {c | IsCoboundary M c}
  zero_mem' := (cob_iff M _).2 ⟨0, fun g => by simp⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨m, hm⟩ := (cob_iff M _).1 ha
    obtain ⟨n, hn⟩ := (cob_iff M _).1 hb
    refine (cob_iff M _).2 ⟨m + n, fun g => ?_⟩
    rw [Pi.add_apply, hm, hn, map_add]; abel
  neg_mem' := by
    intro a ha
    obtain ⟨m, hm⟩ := (cob_iff M _).1 ha
    refine (cob_iff M _).2 ⟨-m, fun g => ?_⟩
    rw [Pi.neg_apply, hm, map_neg]; abel

def cl {G : Grp} (M : GMod G) :
    (G.Carrier → M.ab.Carrier) →+ (G.Carrier → M.ab.Carrier) ⧸ B M := QuotientAddGroup.mk' (B M)

theorem cl_zero {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier) :
    cl M c = 0 ↔ IsCoboundary M c := QuotientAddGroup.eq_zero_iff c

theorem cl_eq {G : Grp} (M : GMod G) (c d : G.Carrier → M.ab.Carrier) :
    cl M c = cl M d ↔ CohomEq M c d := by
  rw [← sub_eq_zero, ← map_sub, cl_zero, sub_eq_add_neg]; exact Iff.rfl

theorem cl_nsmul {G : Grp} (M : GMod G) (k : ℕ) (c : G.Carrier → M.ab.Carrier) :
    cl M (mapNsmul M k c) = k • cl M c := (cl M).map_nsmul k c

theorem cohom_map {G : Grp} {M N : GMod G} (f : GModHom M N) (c d : G.Carrier → M.ab.Carrier)
    (h : CohomEq M c d) : CohomEq N (fun g => f.toFun (c g)) (fun g => f.toFun (d g)) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨homH f m, fun g => ?_⟩
  have h1 : c g + -d g = actH M g m + -m := hm g
  have h2 := congrArg (homH f) h1
  rw [map_add, map_add, map_neg, map_neg] at h2
  have h3 : homH f (actH M g m) = actH N g (homH f m) := f.map_act g m
  rw [h3] at h2
  exact h2

def inflHom {G Q : Grp} (π : GrpQuot G Q) {M N : GMod Q} (f : GModHom M N) :
    GModHom (inflateMod π M) (inflateMod π N) :=
  ⟨f.toFun, f.map_add, fun g x => f.map_act (π.toFun g) x⟩

theorem coc_map {G : Grp} {M N : GMod G} (f : GModHom M N) (c : G.Carrier → M.ab.Carrier)
    (h : IsCocycle M c) : IsCocycle N (fun g => f.toFun (c g)) := by
  intro g k
  show f.toFun (c (G.mul g k)) = _
  rw [h g k, f.map_add, f.map_act]

theorem pi_one {G Q : Grp} (π : GrpQuot G Q) : π.toFun G.one = Q.one := by
  have hm := π.map_mul G.one G.one
  rw [G.one_mul] at hm
  have hmul := congrArg (Q.mul (Q.inv (π.toFun G.one))) hm
  rw [Q.inv_mul, ← Q.mul_assoc, Q.inv_mul, Q.one_mul] at hmul
  exact hmul.symm

theorem infl_inj {G Q : Grp} (π : GrpQuot G Q) (MQ : GMod Q) (c₁ c₂ : Q.Carrier → MQ.ab.Carrier)
    (h : CohomEq (inflateMod π MQ) (inflateCocycle π MQ c₁) (inflateCocycle π MQ c₂)) :
    CohomEq MQ c₁ c₂ := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun q => ?_⟩
  obtain ⟨g, rfl⟩ := π.surj q
  exact hm g

theorem infl_van {G Q : Grp} (π : GrpQuot G Q) (MQ : GMod Q) (c : G.Carrier → MQ.ab.Carrier)
    (hc : IsCocycle (inflateMod π MQ) c) (hv : VanishesOnKer π MQ c) :
    ∃ cQ, IsCocycle MQ cQ ∧ c = inflateCocycle π MQ cQ := by
  have key : ∀ g g', π.toFun g = π.toFun g' → c g = c g' := by
    intro g g' h
    have h1 : c (G.mul g' (G.mul (G.inv g') g))
        = c g' + actH MQ (π.toFun g') (c (G.mul (G.inv g') g)) := hc _ _
    have h2 : c (G.mul (G.inv g') g) = 0 := by
      apply hv
      rw [π.map_mul, h, ← π.map_mul, G.inv_mul, pi_one]
    rw [← G.mul_assoc, G.mul_inv, G.one_mul, h2, map_zero, add_zero] at h1
    exact h1
  choose s hs using π.surj
  refine ⟨fun q => c (s q), ?_, ?_⟩
  · intro p q
    have h1 := hc (s p) (s q)
    have h2 : c (s (Q.mul p q)) = c (G.mul (s p) (s q)) := by
      apply key; rw [hs, π.map_mul, hs, hs]
    show c (s (Q.mul p q)) = MQ.ab.add (c (s p)) (MQ.act p (c (s q)))
    rw [h2, h1]
    show MQ.ab.add (c (s p)) (MQ.act (π.toFun (s p)) (c (s q))) = _
    rw [hs]
  · funext g
    exact key _ _ (hs _).symm

theorem part1 (G Q : Grp) (π : GrpQuot G Q) (MQ : GMod Q) :
      (∀ c₁ c₂, IsCocycle MQ c₁ → IsCocycle MQ c₂ →
        CohomEq (inflateMod π MQ) (inflateCocycle π MQ c₁) (inflateCocycle π MQ c₂) →
        CohomEq MQ c₁ c₂) ∧
      (∀ c, IsCocycle (inflateMod π MQ) c →
        (VanishesOnKer π MQ c ↔
          ∃ cQ, IsCocycle MQ cQ ∧ c = inflateCocycle π MQ cQ)) := by
  refine ⟨fun c₁ c₂ _ _ h => infl_inj π MQ c₁ c₂ h, fun c hc => ⟨infl_van π MQ c hc, ?_⟩⟩
  rintro ⟨cQ, h, rfl⟩ g hg
  show cQ (π.toFun g) = _
  rw [hg]
  have h1 : cQ (Q.mul Q.one Q.one) = cQ Q.one + MQ.act Q.one (cQ Q.one) := h _ _
  rw [Q.one_mul, MQ.act_one] at h1
  exact left_eq_add.1 h1

theorem part2 (G : Grp) (M : GMod G) (z : G.Carrier) (lam : Int)
      (hz : ∀ g, G.mul z g = G.mul g z)
      (hl : ∀ x, M.act z x = abZsmul M.ab lam x)
      (c) (hc : IsCocycle M c) : IsCoboundary M (mapZsmul M (lam - 1) c) := by
  refine (cob_iff M _).2 ⟨c z, fun g => ?_⟩
  have h1 := (coc_iff M c).1 hc z g
  have h2 := (coc_iff M c).1 hc g z
  have h3 : actH M z (c g) = lam • c g := hl _
  rw [hz, h2, h3] at h1
  show (lam - 1) • c g = _
  rw [sub_smul, one_smul, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add, add_comm, ← h1, add_comm]

/-! The finitely generated group. -/

def Fg {r : ℕ} {ds : List ℕ} (_ : ∀ j : Fin ds.length, 0 < ds.get j) : Type := FGAb r ds

section
variable {r : ℕ} {ds : List ℕ} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)

instance (priority := 10) : Add (Fg (r := r) hpos) := ⟨fgAdd hpos⟩
instance (priority := 10) : Zero (Fg (r := r) hpos) := ⟨fgZero hpos⟩
instance (priority := 10) : Neg (Fg (r := r) hpos) := ⟨fgNeg hpos⟩
instance (priority := 10) : Sub (Fg (r := r) hpos) := ⟨fun x y => fgAdd hpos x (fgNeg hpos y)⟩
instance (priority := 10) : SMul ℕ (Fg (r := r) hpos) := ⟨fgNsmul hpos⟩
instance (priority := 10) : SMul ℤ (Fg (r := r) hpos) := ⟨fun k x => match k with
  | Int.ofNat n => fgNsmul hpos n x
  | Int.negSucc n => fgNeg hpos (fgNsmul hpos (n + 1) x)⟩

def phi (x : Fg (r := r) hpos) : (Fin r → ℤ) × ((j : Fin ds.length) → ZMod (ds.get j)) :=
  (x.1, fun j => ((x.2 j).val : ZMod (ds.get j)))

theorem phi_inj : Function.Injective (phi (r := r) hpos) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine Prod.ext h1 (funext fun j => Fin.ext ?_)
  have h3 : ((x.2 j).val : ZMod (ds.get j)) = ((y.2 j).val : ZMod (ds.get j)) := congrFun h2 j
  rw [ZMod.natCast_eq_natCast_iff] at h3
  exact Nat.ModEq.eq_of_lt_of_lt h3 (x.2 j).2 (y.2 j).2

theorem phi_zero : phi (r := r) hpos 0 = 0 :=
  Prod.ext rfl (funext fun _ => Nat.cast_zero)
theorem phi_add (x y : Fg (r := r) hpos) : phi hpos (x + y) = phi hpos x + phi hpos y := by
  refine Prod.ext rfl (funext fun j => ?_)
  show ((((x.2 j).val + (y.2 j).val) % ds.get j : ℕ) : ZMod (ds.get j)) = (x.2 j).val + (y.2 j).val
  rw [ZMod.natCast_mod, Nat.cast_add]
theorem phi_neg (x : Fg (r := r) hpos) : phi hpos (-x) = -phi hpos x := by
  refine Prod.ext rfl (funext fun j => ?_)
  show (((ds.get j - (x.2 j).val) % ds.get j : ℕ) : ZMod (ds.get j)) = -(x.2 j).val
  rw [ZMod.natCast_mod, Nat.cast_sub (x.2 j).2.le, ZMod.natCast_self, zero_sub]
theorem phi_sub (x y : Fg (r := r) hpos) : phi hpos (x - y) = phi hpos x - phi hpos y := by
  rw [sub_eq_add_neg, ← phi_neg, ← phi_add]; rfl
theorem phi_nsmul (x : Fg (r := r) hpos) (n : ℕ) : phi hpos (n • x) = n • phi hpos x := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · show (n : ℤ) * x.1 i = n • x.1 i
    simp
  · show (((n * (x.2 j).val) % ds.get j : ℕ) : ZMod (ds.get j)) = n • ((x.2 j).val : ZMod (ds.get j))
    rw [ZMod.natCast_mod, Nat.cast_mul, nsmul_eq_mul]
theorem phi_zsmul (x : Fg (r := r) hpos) (n : ℤ) : phi hpos (n • x) = n • phi hpos x := by
  cases n with
  | ofNat n =>
    have := phi_nsmul hpos x n
    rw [Int.ofNat_eq_natCast, natCast_zsmul, ← this]; rfl
  | negSucc n =>
    have := phi_nsmul hpos x (n+1)
    rw [negSucc_zsmul, ← this, ← phi_neg]; rfl

instance : AddCommGroup (Fg (r := r) hpos) :=
  Function.Injective.addCommGroup (phi hpos) (phi_inj hpos) (phi_zero hpos) (phi_add hpos)
    (phi_neg hpos) (phi_sub hpos) (phi_nsmul hpos) (phi_zsmul hpos)

theorem mul_iff (m : ℕ) (x : Fg (r := r) hpos) : fgMulSub hpos m x ↔ ∃ y : Fg (r := r) hpos, x = m • y :=
  Iff.rfl

theorem sub_iff (m : ℕ) (x y : Fg (r := r) hpos) :
    fgMulSub hpos m (fgAdd hpos x (fgNeg hpos y)) ↔ ∃ z : Fg (r := r) hpos, x - y = m • z := Iff.rfl

def sg (U : FGSubgroup r hpos) : AddSubgroup (Fg (r := r) hpos) where
  carrier := {x | U.mem x}
  zero_mem' := U.zero_mem
  add_mem' := U.add_mem
  neg_mem' := U.neg_mem

/-- reduction mod m has finite image and detects divisibility -/
theorem red_fin (m : ℕ) (hm : 0 < m) : ∃ (T : Type) (_ : Finite T) (f : Fg (r := r) hpos → T),
    ∀ x y, f x = f y → ∃ z, x - y = m • z := by
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨(Fin r → ZMod m) × ((j : Fin ds.length) → Fin (ds.get j)), inferInstance,
    fun x => (fun i => (x.1 i : ZMod m), x.2), fun x y h => ?_⟩
  have h' : (Prod.mk (fun i => (x.1 i : ZMod m)) x.2 :
      (Fin r → ZMod m) × ((j : Fin ds.length) → Fin (ds.get j))) =
      Prod.mk (fun i => (y.1 i : ZMod m)) y.2 := h
  have h1 : ∀ i, ((x.1 i : ℤ) : ZMod m) = ((y.1 i : ℤ) : ZMod m) :=
    fun i => congrFun (Prod.mk.inj h').1 i
  have h2 : x.2 = y.2 := (Prod.mk.inj h').2
  have h3 : ∀ i, ∃ k : ℤ, x.1 i - y.1 i = m * k := by
    intro i
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h1 i).symm
    exact this
  choose k hk using h3
  let z : Fg (r := r) hpos := (k, fun j => ⟨0, hpos j⟩)
  refine ⟨z, phi_inj hpos ((phi_sub hpos x y).trans (Eq.trans ?_ (phi_nsmul hpos z m).symm))⟩
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · show x.1 i - y.1 i = m • k i
    rw [hk]; simp
  · show ((x.2 j).val : ZMod (ds.get j)) - ((y.2 j).val : ZMod (ds.get j)) = m • ((0 : ℕ) : ZMod (ds.get j))
    rw [h2]; simp

end

theorem alg {A : Type} [AddCommGroup A] (C : AddSubgroup A) (l b d c m : ℕ) (hd : Nat.gcd d l = 1)
    (hC : ∀ y : A, (l ^ b * d) • y ∈ C) (ht : ∀ x : A, (∃ k : ℕ, l ^ k • x = 0) → x ∈ C → x = 0)
    (x y : A) (hx : x ∈ C) (h : l ^ c • x = l ^ (m + b + c) • y) : ∃ z, x = l ^ m • z := by
  have h1 : l ^ c • (x - l ^ (m + b) • y) = 0 := by
    rw [smul_sub, h, ← mul_smul, sub_eq_zero]; congr 1; ring
  have h2 : d • (x - l ^ (m + b) • y) ∈ C := by
    have : d • (x - l ^ (m + b) • y) = d • x - l ^ m • ((l ^ b * d) • y) := by
      rw [smul_sub, ← mul_smul, ← mul_smul]; congr 2; ring
    rw [this]
    exact C.sub_mem (C.nsmul_mem hx _) (C.nsmul_mem (hC y) _)
  have h3 : d • (x - l ^ (m + b) • y) = 0 :=
    ht _ ⟨c, by rw [smul_comm, h1, smul_zero]⟩ h2
  have h4 : addOrderOf (x - l ^ (m + b) • y) ∣ 1 := by
    have hco : Nat.gcd d (l ^ c) = 1 := Nat.Coprime.pow_right c hd
    rw [← hco]
    exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h3) (addOrderOf_dvd_of_nsmul_eq_zero h1)
  have h5 := addOrderOf_dvd_iff_nsmul_eq_zero.1 h4
  rw [one_smul, sub_eq_zero] at h5
  exact ⟨l ^ b • y, by rw [h5, ← mul_smul, pow_add]⟩

theorem split_m (l : ℕ) : ∀ m : ℕ, 1 ≤ m → ∃ b d, Nat.gcd d l = 1 ∧ m ∣ l ^ b * d := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hg : Nat.gcd m l = 1
    · exact ⟨0, m, hg, by simp⟩
    · obtain ⟨k, hk⟩ := Nat.gcd_dvd_left m l
      have hg0 : 0 < Nat.gcd m l := Nat.gcd_pos_of_pos_left _ hm
      have hgl := Nat.gcd_dvd_right m l
      generalize Nat.gcd m l = g at *
      have hk0 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; omega
        · exact h
      have hlt : k < m := by
        have : 2 ≤ g := by omega
        nlinarith
      obtain ⟨b, d, h1, h2⟩ := ih k hlt hk0
      refine ⟨b + 1, d, h1, ?_⟩
      rw [hk, show l ^ (b + 1) * d = l * (l ^ b * d) by ring]
      exact Nat.mul_dvd_mul hgl h2

section
variable {r : ℕ} {ds : List ℕ} {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
  {ell : ℕ} {Gk Gl : Grp} {π : GrpQuot Gk Gl} (K : KummerSystem r hpos ell Gk Gl π)

def kap (N : ℕ) : Fg (r := r) hpos →+
    (Gk.Carrier → (inflateMod π (K.torsMod N)).ab.Carrier) ⧸ B (inflateMod π (K.torsMod N)) :=
  AddMonoidHom.mk' (fun x => cl (inflateMod π (K.torsMod N)) (K.kummer N x)) (fun x y =>
    ((cl_eq _ _ _).2 (K.kummer_add N x y)).trans (map_add (cl _) _ _))

theorem kap_zero (N : ℕ) (x : Fg (r := r) hpos) : kap K N x = 0 ↔ ∃ y : Fg (r := r) hpos, x = ell ^ N • y := by
  have h0 : cl (inflateMod π (K.torsMod N)) (fun _ => (K.torsMod N).ab.zero) = 0 := map_zero (cl _)
  have h1 : kap K N x = 0 ↔ cl (inflateMod π (K.torsMod N)) (K.kummer N x) =
      cl (inflateMod π (K.torsMod N)) (fun _ => (K.torsMod N).ab.zero) :=
    ⟨fun h => Eq.trans h h0.symm, fun h => Eq.trans h h0⟩
  exact h1.trans ((cl_eq _ _ _).trans (K.kummer_ker N x))

theorem kap_nsmul (N k : ℕ) (x : Fg (r := r) hpos)
    (h : IsCoboundary (inflateMod π (K.torsMod N)) (mapNsmul (inflateMod π (K.torsMod N)) k (K.kummer N x))) :
    ∃ y : Fg (r := r) hpos, k • x = ell ^ N • y := by
  exact (kap_zero K N _).1 (((kap K N).map_nsmul k x).trans
    ((cl_nsmul _ _ _).symm.trans ((cl_zero _ _).2 h)))

theorem lev (N : ℕ) (x : Fg (r := r) hpos) (h : InCongLevel K N x) :
    ∃ f, IsCocycle (K.torsMod N) f ∧
      kap K N x = cl (inflateMod π (K.torsMod N)) (inflateCocycle π (K.torsMod N) f) := by
  obtain ⟨c, h1, h2, h3⟩ := h
  obtain ⟨f, hf, rfl⟩ := infl_van π _ c h1 h2
  exact ⟨f, hf, (cl_eq _ _ _).2 h3⟩

theorem kill (N k : ℕ) (x : Fg (r := r) hpos) (f)
    (h : kap K N x = cl (inflateMod π (K.torsMod N)) (inflateCocycle π (K.torsMod N) f))
    (hf : IsCoboundary (K.torsMod N) (mapNsmul (K.torsMod N) k f)) :
    ∃ y : Fg (r := r) hpos, k • x = ell ^ N • y := by
  obtain ⟨m, hm⟩ := hf
  have h2 : IsCoboundary (inflateMod π (K.torsMod N))
      (mapNsmul (inflateMod π (K.torsMod N)) k (inflateCocycle π (K.torsMod N) f)) :=
    ⟨m, fun g => hm (π.toFun g)⟩
  exact (kap_zero K N _).1 (((kap K N).map_nsmul k x).trans
    ((congrArg (fun t => k • t) h).trans ((cl_nsmul _ _ _).symm.trans ((cl_zero _ _).2 h2))))

theorem kap_proj (N : ℕ) (x : Fg (r := r) hpos) (c : Gk.Carrier → (K.torsMod (N+1)).ab.Carrier)
    (h : CohomEq (inflateMod π (K.torsMod (N+1))) (K.kummer (N+1) x) c) :
    kap K N x = cl (inflateMod π (K.torsMod N)) (fun g => (K.proj N).toFun (c g)) :=
  ((cl_eq _ _ _).2 (K.kummer_compat N x)).symm.trans
    ((cl_eq _ _ _).2 (cohom_map (inflHom π (K.proj N)) _ _ h))

theorem lev_down (N : ℕ) (x : Fg (r := r) hpos) (h : InCongLevel K (N+1) x) : InCongLevel K N x := by
  obtain ⟨c, h1, h2, h3⟩ := h
  refine ⟨fun g => (K.proj N).toFun (c g), coc_map (inflHom π (K.proj N)) c h1, ?_,
    (cl_eq _ _ _).1 (kap_proj K N x c h3)⟩
  intro g hg
  show (K.proj N).toFun (c g) = _
  rw [h2 g hg]
  exact map_zero (homH (K.proj N))

theorem part4a (Ctors : FGSubgroup r hpos)
    (hfin : IsFiniteIndex hpos Ctors)
    (ht : ∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos)
    (H : H1MonodromyTorsion K) (seq : ℕ → Fg (r := r) hpos)
    (hs : ∀ N, ∃ z, seq (N+1) - seq N = ell ^ N • z)
    (hc : ∀ N, InCongLevel K N (seq N) ∧ Ctors.mem (seq N)) (N : ℕ) :
    ∃ z, seq N = ell ^ N • z := by
  choose f hf hk using fun N => lev K N (seq N) (hc N).1
  obtain ⟨e, he⟩ := H f hf (fun N => by
    apply infl_inj π
    refine (cl_eq (inflateMod π (K.torsMod N)) _ _).1 ?_
    have h1 := kap_proj K N (seq (N+1)) _ ((cl_eq _ _ _).1 (hk (N+1)))
    have h2 : kap K N (seq (N+1)) = kap K N (seq N) :=
      sub_eq_zero.1 (((kap K N).map_sub _ _).symm.trans ((kap_zero K N _).2 (hs N)))
    exact h1.symm.trans (h2.trans (hk N)))
  obtain ⟨m, hm, hmU⟩ := hfin
  obtain ⟨b, d, hd, k, hk'⟩ := split_m ell m hm
  have hC : ∀ y : Fg (r := r) hpos, (ell ^ b * d) • y ∈ sg hpos Ctors := by
    intro y
    refine hmU _ ⟨(k • y : Fg (r := r) hpos), ?_⟩
    show (ell ^ b * d) • y = m • (k • y)
    rw [hk', mul_smul]
  obtain ⟨y, hy⟩ := kill K _ _ _ _ (hk (N + b + e)) (he (N + b + e))
  obtain ⟨z, hz⟩ := alg (sg hpos Ctors) ell b d e N hd hC (fun x h1 h2 => ht x h1 h2) _ y
    (hc (N + b + e)).2 hy
  have hdiff : ∀ j, ∃ w, seq (N + j) - seq N = ell ^ N • w := by
    intro j
    induction j with
    | zero => exact ⟨0, by rw [smul_zero]; exact sub_self _⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨v, hv⟩ := hs (N + j)
      refine ⟨ell ^ j • v + w, ?_⟩
      rw [smul_add, ← hw, ← mul_smul, ← pow_add, ← hv, ← add_assoc]; abel
  obtain ⟨w, hw⟩ := hdiff (b + e)
  rw [← add_assoc, hz] at hw
  exact ⟨z - w, by rw [smul_sub, ← hw]; abel⟩

end

theorem konig {A : Type} [AddCommGroup A] (l : ℕ)
    (hfin : ∀ m : ℕ, ∃ (T : Type) (_ : Finite T) (f : A → T), ∀ x y, f x = f y → ∃ z, x - y = l ^ m • z)
    (P : ℕ → A → Prop) (hd : ∀ N x, P (N+1) x → P N x) (hne : ∀ N, ∃ x, P N x) :
    ∃ s : ℕ → A, (∀ N, P N (s N)) ∧ ∀ N, ∃ z, s (N+1) - s N = l ^ N • z := by
  have hd' : ∀ N j x, P (N + j) x → P N x := by
    intro N j
    induction j with
    | zero => exact fun x h => h
    | succ j ih => exact fun x h => ih x (hd _ _ h)
  let Good : ℕ → A → Prop := fun N x => ∀ K, ∃ y, P K y ∧ ∃ z, y - x = l ^ N • z
  have step : ∀ N x, Good N x → ∃ x', Good (N+1) x' ∧ ∃ z, x' - x = l ^ N • z := by
    intro N x hx
    choose y hy hz using hx
    obtain ⟨T, hT, f, hf⟩ := hfin (N+1)
    obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber (fun K => f (y K))
    have hinf : (((fun K => f (y K)) ⁻¹' {t}) : Set ℕ).Infinite := Set.infinite_coe_iff.1 ht
    obtain ⟨k0, hk0⟩ := hinf.nonempty
    refine ⟨y k0, fun K => ?_, hz k0⟩
    obtain ⟨k, hk, hlt⟩ := hinf.exists_gt K
    refine ⟨y k, hd' K (k - K) _ (by rw [Nat.add_sub_cancel' hlt.le]; exact hy k), ?_⟩
    apply hf
    exact Eq.trans hk (Eq.symm hk0)
  have h0 : Good 0 0 := fun K => by
    obtain ⟨y, hy⟩ := hne K
    exact ⟨y, hy, y, by simp⟩
  choose nx hn1 hn2 using step
  let S : (N : ℕ) → {x : A // Good N x} := fun N =>
    Nat.rec ⟨0, h0⟩ (fun N s => ⟨nx N s.1 s.2, hn1 N s.1 s.2⟩) N
  have hS : ∀ N, ∃ z, (S (N+1)).1 - (S N).1 = l ^ N • z := fun N => hn2 N (S N).1 (S N).2
  choose y hy hz using fun N => (S N).2 N
  refine ⟨y, hy, fun N => ?_⟩
  obtain ⟨a, ha⟩ := hz N
  obtain ⟨b, hb⟩ := hz (N+1)
  obtain ⟨c, hc⟩ := hS N
  refine ⟨l • b + c - a, ?_⟩
  rw [smul_sub, smul_add, ← mul_smul, ← pow_succ, ← ha, ← hb, ← hc]; abel

theorem part5 {A : Type} [AddCommGroup A] (Q : (A → Prop) → Prop)
    (hi : ∀ C D, Q C → Q D → ∃ E, Q E ∧ ∀ x, E x → C x ∧ D x)
    (hp : ∀ l e : ℕ, l.Prime → ∃ C, Q C ∧ ∀ x, C x → ∃ y : A, x = (l ^ e) • y) :
    ∀ m : ℕ, 1 ≤ m → ∃ C, Q C ∧ ∀ x, C x → ∃ y : A, x = m • y := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n h _ => exact fun _ => hp p n h
  | zero => intro h; omega
  | one =>
    intro _
    obtain ⟨C, h, _⟩ := hp 2 0 Nat.prime_two
    exact ⟨C, h, fun x _ => ⟨x, by simp⟩⟩
  | coprime a b ha hb hab iha ihb =>
    intro _
    obtain ⟨C, hC, h1⟩ := iha (by omega)
    obtain ⟨D, hD, h2⟩ := ihb (by omega)
    obtain ⟨E, hE, h3⟩ := hi C D hC hD
    refine ⟨E, hE, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := h1 x (h3 x hx).1
    obtain ⟨z, hz⟩ := h2 x (h3 x hx).2
    have hbz : (a : ℤ) * Nat.gcdA a b + b * Nat.gcdB a b = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, hab]; rfl
    refine ⟨Nat.gcdA a b • z + Nat.gcdB a b • y, ?_⟩
    have hy' : x = (a : ℤ) • y := by rw [natCast_zsmul]; exact hy
    have hz' : x = (b : ℤ) • z := by rw [natCast_zsmul]; exact hz
    calc x = ((a : ℤ) * Nat.gcdA a b + b * Nat.gcdB a b) • x := by rw [hbz, one_smul]
      _ = ((a : ℤ) * Nat.gcdA a b) • x + ((b : ℤ) * Nat.gcdB a b) • x := add_smul _ _ _
      _ = ((a : ℤ) * Nat.gcdA a b) • ((b : ℤ) • z) + ((b : ℤ) * Nat.gcdB a b) • ((a : ℤ) • y) := by
          rw [← hz', ← hy']
      _ = (a * b) • (Nat.gcdA a b • z + Nat.gcdB a b • y) := by
          rw [← natCast_zsmul, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
          push_cast
          congr 2 <;> ring

theorem of_prime {p : ℕ} (h : p.Prime) : IsPrime p := by
  refine ⟨h.two_le, fun a b hab => ?_⟩
  rcases (Nat.dvd_prime h).1 ⟨b, hab⟩ with h1 | h1
  · exact Or.inl h1
  · right
    have := h.pos
    subst h1
    exact Nat.eq_of_mul_eq_mul_left this (by omega)

end OMA.P356334

open OMA.S_mo_356334 OMA.P356334 in
theorem OMA.solution : type_of% @OMA.S_mo_356334.main := by
  refine ⟨part1, part2, ?_, ?_, ?_⟩
  · intro r ds hpos ell hl Gk Gl π K h
    by_contra hr
    let x : Fg (r := r) hpos := (fun _ => 1, fun j => ⟨0, hpos j⟩)
    obtain ⟨e, he⟩ := h (fun _ => x) (fun N => (sub_iff hpos _ x x).2 ⟨0, by rw [smul_zero]; exact sub_self _⟩)
    obtain ⟨y, hy⟩ := kap_nsmul K (e+1) _ x (he (e+1))
    have h1 : ((ell ^ e : ℕ) : ℤ) * 1 = ((ell ^ (e+1) : ℕ) : ℤ) * y.1 ⟨0, Nat.pos_of_ne_zero hr⟩ :=
      congrFun (congrArg Prod.fst hy) ⟨0, Nat.pos_of_ne_zero hr⟩
    have h2 : ell ^ (e+1) ∣ ell ^ e := by
      rw [← Int.natCast_dvd_natCast]; exact ⟨_, by rw [← h1, mul_one]⟩
    have h3 := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < ell)).1 h2
    omega
  · intro r ds hpos ell hl Gk Gl π K Ctors hfin ht
    refine ⟨fun H => ⟨?_, ?_⟩, ?_⟩
    · intro seq hs hc N
      obtain ⟨z, hz⟩ := part4a K Ctors hfin ht H seq hs hc N
      refine (sub_iff hpos _ (seq N) (0 : Fg (r := r) hpos)).2 ⟨z, ?_⟩
      exact (sub_zero (G := Fg (r := r) hpos) (seq N)).trans hz
    · intro m
      by_contra hcon
      have hcon' : ∀ N, m ≤ N → ∃ x, InCongLevel K N x ∧ Ctors.mem x ∧ ¬ fgMulSub hpos (ell ^ m) x := by
        intro N hN
        by_contra h
        refine hcon ⟨N, hN, fun x h1 h2 => ?_⟩
        by_contra h3
        exact h ⟨x, h1, h2, h3⟩
      have hdown : ∀ j N x, InCongLevel K (N + j) x → InCongLevel K N x := by
        intro j
        induction j with
        | zero => exact fun N x h => h
        | succ j ih => exact fun N x h => ih N x (lev_down K _ x h)
      obtain ⟨s, h1, h2⟩ := konig (A := Fg (r := r) hpos) ell
        (fun k => red_fin hpos (ell ^ k) (Nat.pow_pos (by omega)))
        (fun N x => InCongLevel K N x ∧ Ctors.mem x ∧ ¬ fgMulSub hpos (ell ^ m) x)
        (fun N x h => ⟨lev_down K N x h.1, h.2⟩)
        (fun N => by
          obtain ⟨x, hx, hx'⟩ := hcon' (N + m) (by omega)
          exact ⟨x, hdown m N x hx, hx'⟩)
      exact (h1 m).2.2 (part4a K Ctors hfin ht H s h2 (fun N => ⟨(h1 N).1, (h1 N).2.1⟩) m)
    · intro c b d hd hC hS m x hx hxC
      obtain ⟨f, hf, hk⟩ := lev K _ x hx
      obtain ⟨y, hy⟩ := kill K _ _ x f hk (hS _ f hf)
      exact alg (sg hpos Ctors) ell b d c m hd (fun y => hC _ ⟨y, rfl⟩)
        (fun x h1 h2 => ht x h1 h2) x y hxC hy
  · intro r ds hpos Cong h1 h2 h3 U
    constructor
    · rintro ⟨m, hm, hU⟩
      obtain ⟨C, ⟨D, hD, rfl⟩, hC⟩ := part5 (A := Fg (r := r) hpos)
        (fun S => ∃ C, Cong C ∧ C.mem = S)
        (by
          rintro _ _ ⟨C, hC, rfl⟩ ⟨D, hD, rfl⟩
          obtain ⟨E, hE, h⟩ := h2 C D hC hD
          exact ⟨E.mem, ⟨E, hE, rfl⟩, h⟩)
        (by
          intro l e hl
          obtain ⟨C, hC, h⟩ := h3 l e (of_prime hl)
          exact ⟨C.mem, ⟨C, hC, rfl⟩, h⟩) m hm
      exact ⟨D, hD, fun x hx => hU x (hC x hx)⟩
    · rintro ⟨C, hC, hCU⟩
      obtain ⟨m, hm, h⟩ := h1 C hC
      exact ⟨m, hm, fun x hx => hCU x (h x hx)⟩
