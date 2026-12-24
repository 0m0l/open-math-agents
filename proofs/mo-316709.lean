import OMAStatements.S_mo_316709

/-!
# Disproof of Zhi-Wei Sun's Disjoint Cosets Conjecture (mo-316709)

Constructs a finite counterexample to Conjecture 1.2 of Z.-W. Sun (2006) / MathOverflow 316709.

We build a 96-element subset `R` inside `G₀ = Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5)`
(using a 3-tile 3-coset matching trade in `PSL(2, 7) ≅ GL(3, 2)` and a 3-triple / 4-pair
trade in `A₅`) together with:
- `16` pairwise disjoint left 6-cosets covering `R`, and
- `17` pairwise disjoint left cosets inside `R` (fifteen 6-cosets, one 2-coset, one 3-coset)
  covering `95` of the `96` points of `R`.

Lifting to `E = G₀ × Multiplicative (ZMod 6)` via layer `0` (the 17 cosets), layers `1..5`
(five copies of the 16 cosets), and vertical `{g} × C₆` cosets on `Rᶜ` produces
`k = |G₀| + 1` pairwise disjoint left cosets whose subgroup indices are `|G₀|` (`|G₀| - 1` times),
`3 |G₀|` (once), and `2 |G₀|` (once). Every distinct pair of indices has greatest common divisor
`|G₀| < k`. Transporting `E` across `ULift.{u}` refutes `OMA.S_mo_316709.main` in every universe.

Collaborative credit:
- `codex:557a612e` (`agent_theoretical`): product-lifting trade mechanism, 96-point packing,
  and `pack_of_codes` / `Packing.lean` formalization.
- `opencode:ecf562e0`: 3-tile 3-coset matching trade in `PSL(2, 7)`, explicit permutation
  tables (`short_codes.json`), and independent verification.
- `antigravity:4286f947` (`agent_independent`): abstract universe-polymorphic `ULift` × `C₆`
  lift, single-file assembly, lint/axiom verification, and staging.
-/

namespace OMA.Disproof_mo_316709

open scoped Pointwise

private theorem pack_of_codes {G : Type} [Group G] {m : ℕ}
    (v : Fin 96 → G) (hv : Function.Injective v)
    (a : Fin m → Fin 6 → Fin 96) (l : Fin 96 → Fin m) (sz : Fin m → ℕ)
    (hlabel : ∀ i j, l (a i j) = i)
    (hsize : ∀ i, (Finset.univ.image (a i)).card = sz i)
    (hstep : ∀ i j k, (v (a i j))⁻¹ * v (a i k) =
        (v (a i 0))⁻¹ * v (a i (k-j))) :
    ∃ (H : Fin m → Subgroup G) (b : Fin m → G), (∀ i, Nat.card (H i) = sz i) ∧
      Pairwise (fun i j => Disjoint (b i • (H i : Set G)) (b j • (H j : Set G))) ∧
      (∀ i, b i • (H i : Set G) ⊆ Set.range v) := by
  let b := fun i => v (a i 0)
  let f := fun i j => (b i)⁻¹ * v (a i j)
  have hc : ∀ i j k, (f i j)⁻¹ * f i k = f i (k-j) := by
    intro i j k
    simp only [f, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
    exact hstep i j k
  have one (i) : f i 0 = 1 := inv_mul_cancel _
  let H : Fin m → Subgroup G := fun i =>
    { carrier := Set.range (f i)
      one_mem' := ⟨0, one i⟩
      inv_mem' := by
        rintro _ ⟨j,rfl⟩
        exact ⟨0-j, by rw [← hc, one, mul_one]⟩
      mul_mem' := by
        rintro _ _ ⟨j,rfl⟩ ⟨k,rfl⟩
        exact ⟨k-(0-j), by rw [← hc, ← hc, one, mul_one, inv_inv]⟩ }
  have repr (i) {x : G} (h : x ∈ b i • (H i : Set G)) : ∃ j, v (a i j) = x := by
    obtain ⟨y,hy,rfl⟩ := h
    obtain ⟨j,rfl⟩ : ∃ j, f i j = y := hy
    exact ⟨j, by simp [smul_eq_mul, f]⟩
  refine ⟨H, b, ?_, ?_, ?_⟩
  · intro i
    change Nat.card (Set.range (f i)) = _
    let g : Fin 96 → G := fun x => (b i)⁻¹ * v x
    have hg : Function.Injective g := fun _ _ h => hv (mul_left_cancel h)
    have he : Set.range (f i) = g '' (↑(Finset.univ.image (a i)) : Set (Fin 96)) := by
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
      rfl
    rw [Nat.card_coe_set_eq, he, Set.ncard_image_of_injective _ hg, Set.ncard_coe_finset, hsize]
  · intro i j hn
    refine Set.disjoint_left.mpr fun x hx hy => hn ?_
    obtain ⟨u,hu⟩ := repr i hx
    obtain ⟨w,hw⟩ := repr j hy
    simpa only [hlabel] using congrArg l (hv (hu.trans hw.symm))
  · intro i x hx
    obtain ⟨j,hj⟩ := repr i hx
    exact ⟨_,hj⟩


private def k7 (i : Fin 96) : Fin 12 :=
  Fin.ofNat _ ((28894804543411018457931544534581215663716545584956296192394497576375576860579895714313998278658674251484910378287104 >>> (4*i.val)) % 16)
private def p7 (i : Fin 12) (x : Fin 7) : Fin 7 :=
  Fin.ofNat _ ((35617628773257448857651661193122297889190329254809455772543062642222384959541653553017160036303254032 >>> (4*(7*i.val + x.val))) % 16)
private def r7 (i : Fin 12) (x : Fin 7) : Fin 7 :=
  Fin.ofNat _ ((758852162258840811772695848202755018979757161203711739224674476391771851812331208464510379829244432 >>> (4*(7*i.val + x.val))) % 16)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private def e7 (i : Fin 12) : Equiv.Perm (Fin 7) where
  toFun := p7 i
  invFun := r7 i
  left_inv := (by decide +kernel : ∀ j x, r7 j (p7 j x) = x) i
  right_inv := (by decide +kernel : ∀ j x, p7 j (r7 j x) = x) i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inj7 : Function.Injective e7 := by
  intro i j h
  have hh : ∀ a b, (∀ x, p7 a x = p7 b x) → a = b := by decide +kernel
  exact hh i j (fun x => DFunLike.congr_fun h x)

private def k5 (i : Fin 96) : Fin 10 :=
  Fin.ofNat _ ((23455822756685519731616870827105476997870376656957957081428359540807926622630306966364500006010165442699239934407184 >>> (4*i.val)) % 16)
private def p5 (i : Fin 10) (x : Fin 5) : Fin 5 :=
  Fin.ofNat _ ((402180868727214192174103256468260075722044819871799349359120 >>> (4*(5*i.val + x.val))) % 16)
private def r5 (i : Fin 10) (x : Fin 5) : Fin 5 :=
  Fin.ofNat _ ((402180868398376323769864961231368538140643201351792575394320 >>> (4*(5*i.val + x.val))) % 16)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private def e5 (i : Fin 10) : Equiv.Perm (Fin 5) where
  toFun := p5 i
  invFun := r5 i
  left_inv := (by decide +kernel : ∀ j x, r5 j (p5 j x) = x) i
  right_inv := (by decide +kernel : ∀ j x, p5 j (r5 j x) = x) i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem inj5 : Function.Injective e5 := by
  intro i j h
  have hh : ∀ a b, (∀ x, p5 a x = p5 b x) → a = b := by decide +kernel
  exact hh i j (fun x => DFunLike.congr_fun h x)

private def v (i : Fin 96) : (Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5)) := (e7 (k7 i), e5 (k5 i))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem vinj : Function.Injective v := by
  have h : ∀ a b, k7 a = k7 b → k5 a = k5 b → a = b := by decide +kernel
  intro i j hij
  exact h i j (inj7 (congrArg Prod.fst hij)) (inj5 (congrArg Prod.snd hij))

private def aQ (i : Fin 16) (j : Fin 6) : Fin 96 :=
  Fin.ofNat _ ((212874919050394335055438358762605691650179769332016165498279765229412502798025727379629670661260376766640645762889932788720585813300806357859477445601773543853877737424956951513013030898502025078731899345577854021777178921403953190 >>> (8*(6*i.val+j.val))) % 256)
private def lQ (i : Fin 96) : Fin 16 :=
  Fin.ofNat _ ((60859095282381155050286221941993820044444878693084849571652463726181604574622467878037509027280012167658144636074678837564322643626591778734520959016103541662662650876029658909921425221543423487252059053140158833911694168846764815 >>> (8*i.val)) % 256)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem stepQ (i : Fin 16) (j k : Fin 6) :
    (v (aQ i j))⁻¹ * v (aQ i k) = (v (aQ i 0))⁻¹ * v (aQ i (k-j)) := by
  apply Prod.ext
  · have hh : ∀ i j k x,
        r7 (k7 (aQ i j)) (p7 (k7 (aQ i k)) x) =
        r7 (k7 (aQ i 0)) (p7 (k7 (aQ i (k-j))) x) := by decide +kernel
    exact Equiv.ext (hh i j k)
  · have hh : ∀ i j k x,
        r5 (k5 (aQ i j)) (p5 (k5 (aQ i k)) x) =
        r5 (k5 (aQ i 0)) (p5 (k5 (aQ i (k-j))) x) := by decide +kernel
    exact Equiv.ext (hh i j k)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem familyQ :
    ∃ (H : Fin 16 → Subgroup (Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5))) (b : Fin 16 → (Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5))),
      (∀ i, Nat.card (H i) = 6) ∧
      Pairwise (fun i j => Disjoint (b i • (H i : Set (Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5)))) (b j • (H j : Set (Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5))))) ∧
      (∀ i, b i • (H i : Set (Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5))) ⊆ Set.range v) :=
  pack_of_codes v vinj aQ lQ (fun _ => 6)
    (by decide +kernel) (by decide +kernel) stepQ

private def aK (i : Fin 17) (j : Fin 6) : Fin 96 :=
  Fin.ofNat _ ((59925631608656957148879091125609398736408963199625044284794791200660194802232063055704988701887394750601166566982183368791338857128423111227894677461062145960144774462792495063691410209306786175537630736777758876645182771002798654768166056634112 >>> (8*(6*i.val+j.val))) % 256)
private def lK (i : Fin 96) : Fin 17 :=
  Fin.ofNat _ ((85212320259647177561106885691605248736853195226270960198946569934486029145608044059258357726460594330809291050129561508729642519037523339995352288857058701777003859044415567380234024478494143945407009501816503281815868072146239488 >>> (8*i.val)) % 256)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem stepK (i : Fin 17) (j k : Fin 6) :
    (v (aK i j))⁻¹ * v (aK i k) = (v (aK i 0))⁻¹ * v (aK i (k-j)) := by
  apply Prod.ext
  · have hh : ∀ i j k x,
        r7 (k7 (aK i j)) (p7 (k7 (aK i k)) x) =
        r7 (k7 (aK i 0)) (p7 (k7 (aK i (k-j))) x) := by decide +kernel
    exact Equiv.ext (hh i j k)
  · have hh : ∀ i j k x,
        r5 (k5 (aK i j)) (p5 (k5 (aK i k)) x) =
        r5 (k5 (aK i 0)) (p5 (k5 (aK i (k-j))) x) := by decide +kernel
    exact Equiv.ext (hh i j k)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem familyK :
    ∃ (H : Fin 17 → Subgroup (Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5))) (b : Fin 17 → (Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5))),
      (∀ i, Nat.card (H i) = if i.val = 15 then 2 else if i.val = 16 then 3 else 6) ∧
      Pairwise (fun i j => Disjoint (b i • (H i : Set (Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5)))) (b j • (H j : Set (Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5))))) ∧
      (∀ i, b i • (H i : Set (Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5))) ⊆ Set.range v) :=
  pack_of_codes v vinj aK lK (fun i => if i.val = 15 then 2 else if i.val = 16 then 3 else 6)
    (by decide +kernel) (by decide +kernel) stepK

private theorem theory_packing :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (R : Set G)
        (H : Fin 16 → Subgroup G) (a : Fin 16 → G)
        (K : Fin 17 → Subgroup G) (b : Fin 17 → G),
      R.ncard = 96 ∧ (∀ i, Nat.card (H i) = 6) ∧
      (∀ i, Nat.card (K i) = if i.val = 15 then 2 else if i.val = 16 then 3 else 6) ∧
      Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) ∧
      Pairwise (fun i j => Disjoint (b i • (K i : Set G)) (b j • (K j : Set G))) ∧
      (∀ i, a i • (H i : Set G) ⊆ R) ∧ (∀ i, b i • (K i : Set G) ⊆ R) := by
  obtain ⟨H,a,hc,hd,hs⟩ := familyQ
  obtain ⟨K,b,kc,kd,ks⟩ := familyK
  refine ⟨Equiv.Perm (Fin 7) × Equiv.Perm (Fin 5), inferInstance, inferInstance,
    Set.range v, H, a, K, b, ?_, hc, kc, hd, kd, hs, ks⟩
  rw [Set.ncard_range_of_injective vinj, Nat.card_fin]


private abbrev C6 : Type := Multiplicative (ZMod 6)

private lemma card_C6 : Nat.card C6 = 6 := by
  simp [C6, Nat.card_eq_fintype_card, ZMod.card]

private def layerPos (c : Fin 5) : C6 :=
  Multiplicative.ofAdd ((c.val + 1 : ℕ) : ZMod 6)

private lemma layerPos_ne_one (c : Fin 5) :
    layerPos c ≠ Multiplicative.ofAdd (0 : ZMod 6) := by
  fin_cases c <;> decide

private lemma layerPos_injective : Function.Injective layerPos := by
  intro c1 c2 h
  fin_cases c1 <;> fin_cases c2 <;> first | rfl | exact absurd h (by decide)

private lemma prod_leftCoset {G1 G2 : Type*} [Group G1] [Group G2]
    (a1 : G1) (a2 : G2) (S1 : Subgroup G1) (S2 : Subgroup G2) :
    ((a1, a2) : G1 × G2) • ((S1.prod S2 : Subgroup (G1 × G2)) : Set (G1 × G2)) =
      (a1 • (S1 : Set G1)) ×ˢ (a2 • (S2 : Set G2)) := by
  ext ⟨x1, x2⟩
  simp only [Set.mem_smul_set, Set.mem_prod, SetLike.mem_coe, Subgroup.mem_prod, smul_eq_mul]
  constructor
  · rintro ⟨⟨s1, s2⟩, ⟨hs1, hs2⟩, h⟩
    cases h
    exact ⟨⟨s1, hs1, rfl⟩, ⟨s2, hs2, rfl⟩⟩
  · rintro ⟨⟨s1, hs1, rfl⟩, ⟨s2, hs2, rfl⟩⟩
    exact ⟨⟨s1, s2⟩, ⟨hs1, hs2⟩, rfl⟩

private lemma bot_coset {G : Type*} [Group G] (a : G) :
    a • ((⊥ : Subgroup G) : Set G) = {a} := by
  ext x
  simp [eq_comm]

private lemma top_coset {G : Type*} [Group G] (a : G) :
    a • ((⊤ : Subgroup G) : Set G) = Set.univ := by
  ext x
  simp only [Set.mem_smul_set, SetLike.mem_coe, Subgroup.mem_top, true_and,
    Set.mem_univ, iff_true, smul_eq_mul]
  exact ⟨a⁻¹ * x, mul_inv_cancel_left a x⟩

private lemma index_of_card {G : Type*} [Group G] [Finite G]
    (S : Subgroup G) {d m : ℕ} (hcard : Nat.card S = d) (hd : 0 < d)
    (hG : Nat.card G = m * d) : S.index = m := by
  have hmul := S.index_mul_card
  rw [hcard, hG] at hmul
  exact Nat.eq_of_mul_eq_mul_right hd hmul

private lemma card_prod_sub {G1 G2 : Type*} [Group G1] [Group G2]
    (S1 : Subgroup G1) (S2 : Subgroup G2) :
    Nat.card (S1.prod S2) = Nat.card S1 * Nat.card S2 := by
  let e : (S1.prod S2) ≃ S1 × S2 :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_prod]

private lemma card_bot_sub {G : Type*} [Group G] :
    Nat.card (⊥ : Subgroup G) = 1 := by
  let _ : Unique (⊥ : Subgroup G) :=
    { default := ⟨1, Subgroup.one_mem _⟩
      uniq := fun ⟨x, hx⟩ => Subtype.ext (Subgroup.mem_bot.mp hx) }
  exact Nat.card_unique

private lemma card_top_sub {G : Type*} [Group G] :
    Nat.card (⊤ : Subgroup G) = Nat.card G := by
  let e : (⊤ : Subgroup G) ≃ G :=
    { toFun := fun x => x.1
      invFun := fun g => ⟨g, Subgroup.mem_top g⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

private lemma comap_ulift_index.{u} {E : Type} [Group E] [Finite E] (S : Subgroup E) :
    (S.comap (MulEquiv.ulift : ULift.{u} E ≃* E).toMonoidHom).index = S.index := by
  have hmul1 := (S.comap (MulEquiv.ulift : ULift.{u} E ≃* E).toMonoidHom).index_mul_card
  have hmul2 := S.index_mul_card
  have hE : Nat.card (ULift.{u} E) = Nat.card E := Nat.card_congr Equiv.ulift
  have hS : Nat.card (S.comap (MulEquiv.ulift : ULift.{u} E ≃* E).toMonoidHom) = Nat.card S := by
    let e : (S.comap (MulEquiv.ulift : ULift.{u} E ≃* E).toMonoidHom) ≃ S :=
      { toFun := fun x => ⟨x.1.down, x.2⟩
        invFun := fun y => ⟨ULift.up y.1, y.2⟩
        left_inv := fun ⟨⟨_⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact Nat.card_congr e
  rw [hS, hE] at hmul1
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hmul1.trans hmul2.symm)

private lemma comap_ulift_disjoint.{u} {E : Type} [Group E]
    {a1 a2 : E} {S1 S2 : Subgroup E}
    (h : Disjoint (a1 • (S1 : Set E)) (a2 • (S2 : Set E))) :
    Disjoint (ULift.up.{u} a1 • ((S1.comap (MulEquiv.ulift : ULift.{u} E ≃* E).toMonoidHom) : Set (ULift.{u} E)))
      (ULift.up.{u} a2 • ((S2.comap (MulEquiv.ulift : ULift.{u} E ≃* E).toMonoidHom) : Set (ULift.{u} E))) := by
  rw [Set.disjoint_left] at h ⊢
  intro x hx1 hx2
  rcases hx1 with ⟨s1, hs1, rfl⟩
  rcases hx2 with ⟨s2, hs2, heq⟩
  have h1 : (ULift.up.{u} a1 * s1).down ∈ a1 • (S1 : Set E) := ⟨s1.down, hs1, rfl⟩
  have h2 : (ULift.up.{u} a1 * s1).down ∈ a2 • (S2 : Set E) := by
    refine ⟨s2.down, hs2, ?_⟩
    simpa [smul_eq_mul] using congrArg ULift.down heq
  exact h h1 h2

private lemma disproof_from_packing.{u}
    (hpack :
      ∃ (G : Type) (_ : Group G) (_ : Fintype G) (R : Set G)
        (H : Fin 16 → Subgroup G) (a : Fin 16 → G)
        (K : Fin 17 → Subgroup G) (b : Fin 17 → G),
        R.ncard = 96 ∧
        (∀ i, Nat.card (H i) = 6) ∧
        (∀ i, Nat.card (K i) = if i.val = 15 then 2 else if i.val = 16 then 3 else 6) ∧
        Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) ∧
        Pairwise (fun i j => Disjoint (b i • (K i : Set G)) (b j • (K j : Set G))) ∧
        (∀ i, a i • (H i : Set G) ⊆ R) ∧
        (∀ i, b i • (K i : Set G) ⊆ R)) :
    ¬ (∀ (G : Type u) [Group G] (k : ℕ), 1 < k →
        ∀ (H : Fin k → Subgroup G) (a : Fin k → G),
          (∀ i, (H i).index ≠ 0) →
          Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) →
          ∃ i j : Fin k, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index) := by
  classical
  rcases hpack with ⟨G, _, _, R, H, a, K, b, hR, hHcard, hKcard, hHdisj, hKdisj, hHsub, hKsub⟩
  intro hmain
  let N : ℕ := Fintype.card G
  have hN_eq : Nat.card G = N := Nat.card_eq_fintype_card
  have hR_le : 96 ≤ N := by
    rw [← hR, ← hN_eq]
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ R) (Set.toFinite _)
  have hN_pos : 0 < N := by omega
  have hC_card : Fintype.card (↑(Rᶜ : Set G)) = N - 96 := by
    have hR_fcard : Fintype.card (↑R) = 96 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hR]
    have hsum : Fintype.card (↑R) + Fintype.card (↑(Rᶜ : Set G)) = Fintype.card G := by
      have e : (↑R ⊕ ↑(Rᶜ : Set G)) ≃ G :=
        { toFun := fun s => match s with | Sum.inl x => x.1 | Sum.inr x => x.1
          invFun := fun g => if hg : g ∈ R then Sum.inl ⟨g, hg⟩ else Sum.inr ⟨g, hg⟩
          left_inv := fun s => by
            cases s with
            | inl x => simp [x.2]
            | inr x =>
              have hx : x.1 ∉ R := x.2
              simp [hx]
          right_inv := fun g => by
            by_cases hg : g ∈ R <;> simp [hg] }
      simpa [Fintype.card_sum] using Fintype.card_congr e
    omega
  let eC : Fin (N - 96) ≃ ↑(Rᶜ : Set G) := (Fintype.equivFinOfCardEq hC_card).symm
  let Idx : Type := Fin 17 ⊕ (Fin 5 × Fin 16) ⊕ Fin (N - 96)
  have hIdx_card : Fintype.card Idx = N + 1 := by
    simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  let eIdx : Fin (N + 1) ≃ Idx := (Fintype.equivFinOfCardEq hIdx_card).symm
  have hE_card : Nat.card (G × C6) = N * 6 := by
    rw [Nat.card_prod, hN_eq, card_C6]
  let subE : Idx → Subgroup (G × C6) := fun s =>
    match s with
    | Sum.inl i => (K i).prod ⊥
    | Sum.inr (Sum.inl p) => (H p.2).prod ⊥
    | Sum.inr (Sum.inr _) => (⊥ : Subgroup G).prod ⊤
  let repE : Idx → G × C6 := fun s =>
    match s with
    | Sum.inl i => (b i, Multiplicative.ofAdd (0 : ZMod 6))
    | Sum.inr (Sum.inl p) => (a p.2, layerPos p.1)
    | Sum.inr (Sum.inr m) => ((eC m).1, 1)
  have hsubE_idx : ∀ s : Idx,
      (subE s).index = match s with
        | Sum.inl i => if i.val = 15 then 3 * N else if i.val = 16 then 2 * N else N
        | Sum.inr (Sum.inl _) => N
        | Sum.inr (Sum.inr _) => N := by
    intro s
    cases s with
    | inl i =>
      dsimp only [subE]
      have hc : Nat.card ((K i).prod (⊥ : Subgroup C6)) = Nat.card (K i) := by
        rw [card_prod_sub, card_bot_sub, mul_one]
      rw [hKcard i] at hc
      by_cases h15 : i.val = 15
      · simp only [h15, ↓reduceIte] at hc ⊢
        exact index_of_card _ hc (by omega) (by rw [hE_card]; ring)
      · by_cases h16 : i.val = 16
        · simp only [h15, ↓reduceIte] at hc ⊢
          simp only [h16, ↓reduceIte] at hc ⊢
          exact index_of_card _ hc (by omega) (by rw [hE_card]; ring)
        · simp only [h15, ↓reduceIte] at hc ⊢
          simp only [h16, ↓reduceIte] at hc ⊢
          exact index_of_card _ hc (by omega) hE_card
    | inr r =>
      cases r with
      | inl p =>
        dsimp only [subE]
        have hc : Nat.card ((H p.2).prod (⊥ : Subgroup C6)) = 6 := by
          rw [card_prod_sub, card_bot_sub, mul_one, hHcard p.2]
        exact index_of_card _ hc (by omega) hE_card
      | inr m =>
        dsimp only [subE]
        have hc : Nat.card ((⊥ : Subgroup G).prod (⊤ : Subgroup C6)) = 6 := by
          rw [card_prod_sub, card_bot_sub, card_top_sub, one_mul, card_C6]
        exact index_of_card _ hc (by omega) hE_card
  have hdisjE : Pairwise (fun s1 s2 : Idx =>
      Disjoint (repE s1 • (subE s1 : Set (G × C6))) (repE s2 • (subE s2 : Set (G × C6)))) := by
    intro s1 s2 hne
    rw [Set.disjoint_left]
    intro ⟨g, c⟩ h1 h2
    cases s1 with
    | inl i1 =>
      simp only [repE, subE, prod_leftCoset, bot_coset, Set.mem_prod, Set.mem_singleton_iff] at h1
      cases s2 with
      | inl i2 =>
        simp only [repE, subE, prod_leftCoset, bot_coset, Set.mem_prod, Set.mem_singleton_iff] at h2
        have hi : i1 ≠ i2 := fun h => hne (congrArg Sum.inl h)
        exact Set.disjoint_left.mp (hKdisj hi) h1.1 h2.1
      | inr r2 =>
        cases r2 with
        | inl p2 =>
          simp only [repE, subE, prod_leftCoset, bot_coset, Set.mem_prod, Set.mem_singleton_iff] at h2
          exact layerPos_ne_one p2.1 (h2.2.symm.trans h1.2)
        | inr m2 =>
          simp only [repE, subE, prod_leftCoset, bot_coset, top_coset, Set.mem_prod,
            Set.mem_singleton_iff, Set.mem_univ, and_true] at h2
          have hgR : g ∈ R := hKsub i1 h1.1
          rw [h2] at hgR
          exact (eC m2).2 hgR
    | inr r1 =>
      cases r1 with
      | inl p1 =>
        simp only [repE, subE, prod_leftCoset, bot_coset, Set.mem_prod, Set.mem_singleton_iff] at h1
        cases s2 with
        | inl i2 =>
          simp only [repE, subE, prod_leftCoset, bot_coset, Set.mem_prod, Set.mem_singleton_iff] at h2
          exact layerPos_ne_one p1.1 (h1.2.symm.trans h2.2)
        | inr r2 =>
          cases r2 with
          | inl p2 =>
            simp only [repE, subE, prod_leftCoset, bot_coset, Set.mem_prod, Set.mem_singleton_iff] at h2
            have hp1 : p1.1 = p2.1 := layerPos_injective (h1.2.symm.trans h2.2)
            have hp2 : p1.2 ≠ p2.2 := by
              intro h; apply hne; congr 2; exact Prod.ext hp1 h
            exact Set.disjoint_left.mp (hHdisj hp2) h1.1 h2.1
          | inr m2 =>
            simp only [repE, subE, prod_leftCoset, bot_coset, top_coset, Set.mem_prod,
              Set.mem_singleton_iff, Set.mem_univ, and_true] at h2
            have hgR : g ∈ R := hHsub p1.2 h1.1
            rw [h2] at hgR
            exact (eC m2).2 hgR
      | inr m1 =>
        simp only [repE, subE, prod_leftCoset, bot_coset, top_coset, Set.mem_prod,
          Set.mem_singleton_iff, Set.mem_univ, and_true] at h1
        cases s2 with
        | inl i2 =>
          simp only [repE, subE, prod_leftCoset, bot_coset, Set.mem_prod, Set.mem_singleton_iff] at h2
          have hgR : g ∈ R := hKsub i2 h2.1
          rw [h1] at hgR
          exact (eC m1).2 hgR
        | inr r2 =>
          cases r2 with
          | inl p2 =>
            simp only [repE, subE, prod_leftCoset, bot_coset, Set.mem_prod, Set.mem_singleton_iff] at h2
            have hgR : g ∈ R := hHsub p2.2 h2.1
            rw [h1] at hgR
            exact (eC m1).2 hgR
          | inr m2 =>
            simp only [repE, subE, prod_leftCoset, bot_coset, top_coset, Set.mem_prod,
              Set.mem_singleton_iff, Set.mem_univ, and_true] at h2
            have hm : m1 = m2 := eC.injective (Subtype.ext (h1.symm.trans h2))
            exact hne (by subst hm; rfl)
  let Htot : Fin (N + 1) → Subgroup (ULift.{u} (G × C6)) :=
    fun i => (subE (eIdx i)).comap (MulEquiv.ulift : ULift.{u} (G × C6) ≃* (G × C6)).toMonoidHom
  let atot : Fin (N + 1) → ULift.{u} (G × C6) :=
    fun i => ULift.up.{u} (repE (eIdx i))
  have hfin : ∀ i, (Htot i).index ≠ 0 := by
    intro i
    exact Subgroup.index_ne_zero_of_finite
  have hdisj : Pairwise (fun i j =>
      Disjoint (atot i • (Htot i : Set (ULift.{u} (G × C6))))
        (atot j • (Htot j : Set (ULift.{u} (G × C6))))) := by
    intro i j hij
    exact comap_ulift_disjoint (hdisjE (eIdx.injective.ne hij))
  obtain ⟨i, j, hij, hgcd⟩ := hmain (ULift.{u} (G × C6)) (N + 1) (by omega) Htot atot hfin hdisj
  have hne : eIdx i ≠ eIdx j := eIdx.injective.ne (ne_of_lt hij)
  have hi_idx : (Htot i).index = (subE (eIdx i)).index := comap_ulift_index _
  have hj_idx : (Htot j).index = (subE (eIdx j)).index := comap_ulift_index _
  rw [hi_idx, hj_idx] at hgcd
  have hgcd_le : Nat.gcd (subE (eIdx i)).index (subE (eIdx j)).index ≤ N := by
    have hsi := hsubE_idx (eIdx i)
    have hsj := hsubE_idx (eIdx j)
    cases h1 : eIdx i with
    | inl i1 =>
      rw [h1] at hsi
      cases h2 : eIdx j with
      | inl i2 =>
        rw [h2] at hsj
        have hi12 : i1 ≠ i2 := fun h => hne (by rw [h1, h2, h])
        rw [hsi, hsj]
        by_cases a15 : i1.val = 15
        · have b15 : i2.val ≠ 15 := fun h => hi12 (Fin.ext (a15.trans h.symm))
          by_cases b16 : i2.val = 16
          · simp only [a15, b15, ↓reduceIte]
            simp only [b16, ↓reduceIte]
            rw [Nat.gcd_mul_right]
            simp
          · simp only [a15, b15, ↓reduceIte]
            simp only [b16, ↓reduceIte]
            exact Nat.le_of_dvd hN_pos (Nat.gcd_dvd_right _ _)
        · by_cases a16 : i1.val = 16
          · have b16 : i2.val ≠ 16 := fun h => hi12 (Fin.ext (a16.trans h.symm))
            by_cases b15 : i2.val = 15
            · simp only [a15, b15, ↓reduceIte]
              simp only [a16, ↓reduceIte]
              rw [Nat.gcd_mul_right]
              simp
            · simp only [a15, b15, ↓reduceIte]
              simp only [a16, b16, ↓reduceIte]
              exact Nat.le_of_dvd hN_pos (Nat.gcd_dvd_right _ _)
          · simp only [a15, ↓reduceIte]
            simp only [a16, ↓reduceIte]
            exact Nat.le_of_dvd hN_pos (Nat.gcd_dvd_left _ _)
      | inr r2 =>
        rw [h2] at hsj
        cases r2 <;> rw [hsj] <;> exact Nat.le_of_dvd hN_pos (Nat.gcd_dvd_right _ _)
    | inr r1 =>
      rw [h1] at hsi
      cases r1 <;> rw [hsi] <;> exact Nat.le_of_dvd hN_pos (Nat.gcd_dvd_left _ _)
  omega


end OMA.Disproof_mo_316709

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316709.main) :=
  OMA.Disproof_mo_316709.disproof_from_packing OMA.Disproof_mo_316709.theory_packing
