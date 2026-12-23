import OMAStatements.S_mo_136648

/-!
Count profile-compatible labelings of a graph twice, first by their root and
then by their labeled adjacency relation. The project board supplied the
weighting formula and its interpretation when several roots are eligible.
-/
-- uses note #595769
namespace OMA.S_mo_136648
variable {k : ℕ} {d : Fin k → ℕ} {G : Graph d}

private theorem walk_bound (h : fixedLayers d G) {a b : Vertex d} (p : G.Walk a b) :
    level a ≤ level b + p.length := by
  induction p with
  | nil => simp
  | @cons a b c e q ih =>
    have := h.1 a b e
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem down_bound (h : fixedLayers d G) (v : Vertex d) : G.dist v (root d) ≤ level v := by
  generalize hn : level v = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : v = root d
    · subst v
      simp
    · obtain ⟨u,e,he⟩ := h.2 v hv
      have hu := ih (level u) (by omega) u rfl
      have ht := e.reachable.dist_triangle_left (root d)
      have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr e
      omega

private theorem neighbor_down {a b : Vertex d} (hc : G.Connected) (hne : a ≠ b) :
    ∃ u, G.Adj a u ∧ G.dist u b + 1 = G.dist a b := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  cases p with
  | nil => contradiction
  | @cons a u b e q =>
    refine ⟨u,e,?_⟩
    have hq := SimpleGraph.dist_le q
    have ht := e.reachable.dist_triangle_left b
    have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr e
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

theorem fixedLayers_iff_dist (hc : G.Connected) :
    fixedLayers d G ↔ ∀ v, G.dist (root d) v = level v := by
  constructor
  · intro h v
    rw [SimpleGraph.dist_comm]
    refine le_antisymm (down_bound h v) ?_
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist v (root d)
    rw [← hp]
    simpa [root,level] using walk_bound h p
  · intro h
    constructor
    · intro u v e
      have ht := e.symm.reachable.dist_triangle_right (root d)
      have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr e.symm
      rw [← h u, ← h v]
      omega
    · intro v hv
      obtain ⟨u,e,he⟩ := neighbor_down hc hv
      exact ⟨u,e,by simpa only [← h, SimpleGraph.dist_comm (u := root d)] using he⟩



private def compatibleEquiv {A B I : Type*} (f : A → I) (g : B → I) :
    {e : A ≃ B // ∀ x, g (e x) = f x} ≃
    (∀ i, {x // f x = i} ≃ {y // g y = i}) where
  toFun e i := {
    toFun := fun x => ⟨e.1 x, (e.2 x).trans x.2⟩
    invFun := fun y => ⟨e.1.symm y, by rw [← e.2, e.1.apply_symm_apply]; exact y.2⟩
    left_inv := fun x => Subtype.ext (e.1.symm_apply_apply x)
    right_inv := fun y => Subtype.ext (e.1.apply_symm_apply y) }
  invFun t := ⟨((Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight t)).trans (Equiv.sigmaFiberEquiv g), fun x => (t _ ⟨x,rfl⟩).2⟩
  left_inv e := by ext; rfl
  right_inv t := by
    funext i
    ext ⟨x,hx⟩
    subst i
    rfl

variable {k : ℕ} {d : Fin k → ℕ}
def labelBin (v : Vertex d) : Fin (k+1) :=
  match v with
  | .inl _ => 0
  | .inr ⟨i,_⟩ => i.succ

private def zeroFiber : {x : Vertex d // labelBin x = 0} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨root d,rfl⟩
  left_inv := by
    rintro ⟨(_ | ⟨i,j⟩),h⟩
    · rfl
    · exact (Fin.succ_ne_zero i h).elim
  right_inv _ := rfl

private def succFiber (i : Fin k) : {x : Vertex d // labelBin x = i.succ} ≃ Fin (d i) where
  toFun := by
    rintro ⟨(_ | ⟨j,x⟩),h⟩
    · exact (Fin.succ_ne_zero i h.symm).elim
    · exact (Fin.succ_inj.mp h) ▸ x
  invFun x := ⟨.inr ⟨i,x⟩,rfl⟩
  left_inv := by
    rintro ⟨(_ | ⟨j,x⟩),h⟩
    · exact (Fin.succ_ne_zero i h.symm).elim
    · obtain rfl := Fin.succ_inj.mp h
      rfl
  right_inv _ := rfl

theorem count_layer_bijections {A : Type*} [Fintype A] (f : A → Fin (k+1))
    (h : ∀ i, Nat.card {x // f x = i} = Nat.card {v : Vertex d // labelBin v = i}) :
    Nat.card {e : A ≃ Vertex d // ∀ x, labelBin (e x) = f x} =
      ∏ i, (d i).factorial := by
  classical
  rw [Nat.card_congr (compatibleEquiv f labelBin), Nat.card_pi]
  have factor (i : Fin (k+1)) : Nat.card ({x // f x = i} ≃
      {v : Vertex d // labelBin v = i}) = (Nat.card {v : Vertex d // labelBin v = i}).factorial := by
    have e := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h i)
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, ← Nat.card_eq_fintype_card, h i]
  simp_rw [factor]
  rw [Fin.prod_univ_succ, Nat.card_congr (zeroFiber (d := d))]
  have hs (i : Fin k) := Nat.card_congr (succFiber (d := d) i)
  simp_rw [hs]
  simp

variable {G : Graph d}

private theorem mapEdistLe {J : Graph d} (e : G ≃g J) (a b : Vertex d) :
    J.edist (e a) (e b) ≤ G.edist a b := by
  by_cases h : G.edist a b = ⊤
  · simp [h]
  obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top h
  rw [← hp]
  simpa using SimpleGraph.edist_le (p.map e.toHom)

private theorem mapEdist {J : Graph d} (e : G ≃g J) (a b : Vertex d) :
    J.edist (e a) (e b) = G.edist a b := by
  apply le_antisymm (mapEdistLe e a b)
  simpa using mapEdistLe e.symm (e a) (e b)

private theorem mapDist {J : Graph d} (e : G ≃g J) (a b : Vertex d) :
    J.dist (e a) (e b) = G.dist a b := congrArg ENat.toNat (mapEdist e a b)

private theorem mapDiam {J : Graph d} (e : G ≃g J) : J.diam = G.diam := by
  apply congrArg ENat.toNat
  simp only [SimpleGraph.ediam_eq_iSup_iSup_edist]
  rw [← e.toEquiv.iSup_comp]
  apply iSup_congr
  intro a
  rw [← e.toEquiv.iSup_comp]
  exact iSup_congr (mapEdist e a)

private theorem mapGood {J : Graph d} {t c} (e : G ≃g J) (h : graphConditions t c G) :
    graphConditions t c J := by
  refine ⟨e.connected_iff.mp h.1, (mapDiam e).trans h.2.1, fun ht => e.isTree_iff.mp (h.2.2.1 ht), ?_⟩
  intro n hn v
  obtain ⟨u,rfl⟩ := e.surjective v
  rw [← Set.ncard_congr' (e.mapNeighborSet u)]
  exact h.2.2.2 n hn u

private theorem mapProfile {J : Graph d} (e : G ≃g J) (r : Vertex d) :
    profile d G r ↔ profile d J (e r) := by
  have eqn (i : Fin k) : {v : Vertex d | G.dist r v = i.val + 1}.ncard =
      {v : Vertex d | J.dist (e r) v = i.val + 1}.ncard :=
    Set.ncard_congr' (e.toEquiv.subtypeEquiv fun v => by
      change (G.dist r v = _) ↔ (J.dist (e r) (e v) = _)
      rw [mapDist])
  simp only [profile, ← eqn]


private def Fits (G : Graph d) (r : Vertex d) (p : Equiv.Perm (Vertex d)) : Prop :=
  ∀ x, level (p x) = G.dist r x

private theorem label_val (x : Vertex d) : (labelBin x).val = level x := by
  cases x <;> rfl

private theorem level_zero (x : Vertex d) : level x = 0 ↔ x = root d := by
  cases x with
  | inl a => simp [level,root]
  | inr p => simp [level,root]

private theorem fits_root {r : Vertex d} {p : Equiv.Perm (Vertex d)} (h : Fits G r p) :
    p r = root d := (level_zero _).mp (by simpa using h r)

private theorem fits_profile {r : Vertex d} {p : Equiv.Perm (Vertex d)} (h : Fits G r p) :
    profile d G r := by
  intro i
  rw [← Nat.card_coe_set_eq]
  let e := p.subtypeEquiv (p := fun v => G.dist r v = i.val+1)
    (q := fun v => labelBin v = i.succ) fun v => by
      rw [← h v, Fin.ext_iff, label_val]; rfl
  exact (Nat.card_congr (e.trans (succFiber i))).trans (Nat.card_fin _)

private theorem countFits {t c} (hg : graphConditions t c G) (r : Vertex d) (hr : profile d G r) :
    Nat.card {p : Equiv.Perm (Vertex d) // Fits G r p} = ∏ i, (d i).factorial := by
  classical
  let f (x : Vertex d) : Fin (k+1) := ⟨G.dist r x, Nat.lt_succ_of_le
    ((SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hg.1)).trans_eq hg.2.1)⟩
  have e := Equiv.subtypeEquivRight (p := Fits G r) (q := fun p => ∀ x, labelBin (p x) = f x)
    (fun p => forall_congr' fun x => by rw [Fin.ext_iff,label_val])
  rw [Nat.card_congr e]
  apply count_layer_bijections
  intro i
  induction i using Fin.cases with
  | zero =>
    have hz (v : Vertex d) : f v = 0 ↔ v = r := by
      rw [Fin.ext_iff]; exact hg.1.dist_eq_zero_iff.trans eq_comm
    let z : {v // f v = 0} ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => ⟨r,(hz r).mpr rfl⟩
      left_inv := fun v => Subtype.ext ((hz v).mp v.2).symm
      right_inv := fun _ => rfl }
    exact Nat.card_congr (z.trans zeroFiber.symm)
  | succ i =>
    have hq := Nat.card_congr (succFiber (d := d) i)
    rw [hq, Nat.card_fin]
    convert hr i using 1
    rw [← Nat.card_coe_set_eq]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun v => Fin.ext_iff)


open scoped Classical

private abbrev Eligible (b : Bool) (G : Graph d) :=
  {r : Vertex d // (b = true → r = root d) ∧ profile d G r}

private abbrev Sends (b : Bool) (G J : Graph d) (p : Equiv.Perm (Vertex d)) :=
  (b = true → p (root d) = root d) ∧ ∀ u v, J.Adj (p u) (p v) ↔ G.Adj u v

private def toIso {b G J} {p : Equiv.Perm (Vertex d)} (h : Sends b G J p) : G ≃g J :=
  { p with map_rel_iff' := h.2 _ _ }

private theorem sends_map (p : Equiv.Perm (Vertex d)) {b} (hr : b = true → p (root d) = root d) :
    Sends b G (G.map p) p := ⟨hr,fun _ _ => (SimpleGraph.Iso.map p G).map_rel_iff⟩

private theorem target_unique {J H : Graph d} {p : Equiv.Perm (Vertex d)} {b} (h : Sends b G J p)
    (j : Sends b G H p) : J = H := by
  ext u v
  obtain ⟨x,rfl⟩ := p.surjective u
  obtain ⟨y,rfl⟩ := p.surjective v
  exact (h.2 _ _).trans (j.2 _ _).symm

private theorem fixed_iff_fits {J : Graph d} (e : G ≃g J) (hc : G.Connected) :
    fixedLayers d J ↔ Fits G (e.symm (root d)) e.toEquiv := by
  rw [fixedLayers_iff_dist (e.connected_iff.mp hc)]
  constructor
  · intro h v
    have he := mapDist e (e.symm (root d)) v
    simpa using (h (e v)).symm.trans (by simpa using he)
  · intro h v
    obtain ⟨x,rfl⟩ := e.surjective v
    have he := mapDist e (e.symm (root d)) x
    exact (by simpa using he : J.dist (root d) (e x) = _).trans (h x).symm

private abbrev InClass (b : Bool) (G : Graph d) :=
  {J : Graph d // J ∈ isoClass d b G ∧ fixedLayers d J}

private def flatten {b : Bool} {G : Graph d}
    (x : Σ J : InClass b G, {p // Sends b G J.1 p}) :
    Equiv.Perm (Vertex d) := x.2.1

private theorem flatten_injective {b : Bool} (G : Graph d) :
    Function.Injective (flatten (b := b) (G := G)) := by
  rintro ⟨⟨J,hj⟩,⟨p,hp⟩⟩ ⟨⟨H,hh⟩,⟨q,hq⟩⟩ he
  change p = q at he
  subst q
  obtain rfl := target_unique hp hq
  rfl

private theorem sameLabeling {b : Bool} {G : Graph d}
    (x y : Σ r : Eligible b G, {p // Fits G r.1 p}) (h : x.2.1 = y.2.1) : x = y := by
  obtain ⟨⟨a,ha⟩,⟨p,hp⟩⟩ := x
  obtain ⟨⟨c,hc⟩,⟨q,hq⟩⟩ := y
  change p = q at h
  subst q
  obtain rfl := p.injective ((fits_root hp).trans (fits_root hq).symm)
  rfl

private noncomputable def labelingEquiv {b : Bool} (hc : G.Connected) :
    (Σ J : InClass b G, {p // Sends b G J.1 p}) ≃
    (Σ r : Eligible b G, {p // Fits G r.1 p}) := by
  let f (x : Σ J : InClass b G, {p // Sends b G J.1 p}) :
      Σ r : Eligible b G, {p // Fits G r.1 p} := by
    let e := toIso x.2.2
    have ht := (fixed_iff_fits e hc).mp x.1.2.2
    exact ⟨⟨e.symm (root d),fun hb => e.injective (by
      rw [e.apply_symm_apply]; exact (x.2.2.1 hb).symm),fits_profile ht⟩,⟨x.2.1,ht⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    exact flatten_injective G (congrArg (fun z : Σ r : Eligible b G, {p // Fits G r.1 p} => z.2.1) he)
  · rintro ⟨⟨r,hr⟩,⟨p,hp⟩⟩
    have hroot := fits_root hp
    have hfix (hb : b = true) : p (root d) = root d := hr.1 hb ▸ hroot
    let e := SimpleGraph.Iso.map p G
    have er : e.symm (root d) = r := e.injective (by rw [e.apply_symm_apply]; exact hroot.symm)
    have hl : fixedLayers d (G.map p) := (fixed_iff_fits e hc).mpr (by rw [er]; exact hp)
    refine ⟨⟨⟨G.map p,⟨⟨e,hfix⟩,hl⟩⟩,⟨p,sends_map p hfix⟩⟩,?_⟩
    exact sameLabeling _ _ rfl


private noncomputable def isoTorsor {b : Bool} {J : Graph d} (h : J ∈ isoClass d b G) :
    {p // Sends b G J p} ≃ {q // Sends b J J q} := by
  let e := h.choose
  have hr : b = true → e (root d) = root d := h.choose_spec
  have hs (hb : b = true) : e.symm (root d) = root d := e.injective (by simp [hr hb])
  exact {
    toFun := fun p => ⟨e.symm.toEquiv.trans p.1, fun hb => by
      change p.1 (e.symm (root d)) = _; rw [hs hb,p.2.1 hb],
      fun u v => (p.2.2 _ _).trans e.symm.map_rel_iff⟩
    invFun := fun q => ⟨e.toEquiv.trans q.1, fun hb => by
      change q.1 (e (root d)) = _; rw [hr hb,q.2.1 hb],
      fun u v => (q.2.2 _ _).trans e.map_rel_iff⟩
    left_inv := fun p => Subtype.ext (Equiv.ext fun x => by
      change p.1 (e.symm (e x)) = p.1 x; simp)
    right_inv := fun q => Subtype.ext (Equiv.ext fun x => by
      change q.1 (e (e.symm x)) = q.1 x; simp) }

set_option maxHeartbeats 1600000 in
private theorem class_mass {b t c} (hg : graphConditions t c G) :
    ∑ H : InClass b G, automorphisms d b H.1 =
      Nat.card (Eligible b G) * ∏ i, (d i).factorial := by
  classical
  have h := Nat.card_congr (labelingEquiv (b := b) hg.1)
  rw [Nat.card_sigma, Nat.card_sigma] at h
  have h1 (H : InClass b G) : Nat.card {p // Sends b G H.1 p} = automorphisms d b H.1 :=
    (Nat.card_congr (isoTorsor H.2.1)).trans (Nat.card_coe_set_eq _)
  simpa only [h1, fun r : Eligible b G => countFits hg r.1 r.2.2, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.card_eq_fintype_card] using h



private theorem memSelf (b : Bool) (G : Graph d) : G ∈ isoClass d b G :=
  ⟨SimpleGraph.Iso.refl,fun _ => rfl⟩

private theorem memTrans {b} {J H : Graph d} (h : J ∈ isoClass d b G) (j : H ∈ isoClass d b J) :
    H ∈ isoClass d b G := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := j
  exact ⟨e.trans f,fun hb => by change f (e _) = _; rw [he hb,hf hb]⟩

private theorem memSymm {b} {J : Graph d} (h : J ∈ isoClass d b G) :
    G ∈ isoClass d b J := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm,fun hb => e.injective (by simp [he hb])⟩

private theorem class_eq_iff {b} {J : Graph d} :
    isoClass d b J = isoClass d b G ↔ J ∈ isoClass d b G := by
  constructor
  · intro he
    rw [← he]
    exact memSelf b J
  · intro h
    exact Set.ext fun H => ⟨memTrans h,memTrans (memSymm h)⟩

private abbrev Valid (b t : Bool) (c : Option ℕ) (G : Graph d) :=
  graphConditions t c G ∧ ∃ r : Vertex d, (b = true → r = root d) ∧ profile d G r

private abbrev Classes (d : Fin k → ℕ) (b t : Bool) (c : Option ℕ) :=
  ↥(isoClass d b '' {G : Graph d | Valid b t c G})

private abbrev Labeled (d : Fin k → ℕ) (t : Bool) (c : Option ℕ) :=
  {G : Graph d // graphConditions t c G ∧ fixedLayers d G}

private theorem labelValid (b : Bool) {t c} (x : Labeled d t c) : Valid b t c x.1 := by
  refine ⟨x.2.1,root d,fun _ => rfl, fits_profile (p := Equiv.refl _) ?_⟩
  exact fun v => ((fixedLayers_iff_dist x.2.1.1).mp x.2.2 v).symm

private def toClass (b : Bool) {t c} (x : Labeled d t c) : Classes d b t c :=
  ⟨isoClass d b x.1,x.1,labelValid b x,rfl⟩

private def classFiber {b t c} (hg : Valid b t c G) :
    {x : Labeled d t c // toClass b x = ⟨isoClass d b G,G,hg,rfl⟩} ≃ InClass b G where
  toFun x := ⟨x.1.1,class_eq_iff.mp (congrArg Subtype.val x.2),x.1.2.2⟩
  invFun H := ⟨⟨H.1,mapGood H.2.1.choose hg.1,H.2.2⟩,Subtype.ext (class_eq_iff.mpr H.2.1)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def denominator (b : Bool) (G : Graph d) : ℕ :=
  if b = true then 1 else {r : Vertex d | profile d G r}.ncard

private theorem denom_card {b t c} (hg : Valid b t c G) :
    denominator b G = Nat.card (Eligible b G) := by
  cases b with
  | false =>
    unfold denominator
    simp only [Bool.false_eq_true, if_false]
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp))
  | true =>
    have ⟨r,hr,hp⟩ := hg.2
    have ep : Eligible true G ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => ⟨r,hr,hp⟩
      left_inv := fun x => Subtype.ext ((hr rfl).trans (x.2.1 rfl).symm)
      right_inv := fun _ => rfl }
    simpa [denominator] using (Nat.card_congr ep).symm

private theorem denom_invariant {b} {J : Graph d} (hj : J ∈ isoClass d b G) :
    denominator b J = denominator b G := by
  obtain ⟨e,he⟩ := hj
  unfold denominator
  split_ifs
  · rfl
  exact (Set.ncard_congr' (e.toEquiv.subtypeEquiv fun r => mapProfile e r)).symm


private noncomputable def weight (b : Bool) (G : Graph d) : ℚ :=
  (automorphisms d b G : ℚ) / (denominator b G : ℚ)

set_option maxHeartbeats 1600000 in
private theorem fiber_sum {b t c} (C : Classes d b t c) :
    ∑ x : {x : Labeled d t c // toClass b x = C}, weight b x.1.1 =
      (∏ i, ((d i).factorial : ℚ)) := by
  obtain ⟨C,B,hB,rfl⟩ := C
  change Valid b t c B at hB
  trans ∑ H : InClass b B, weight b H.1
  · apply Fintype.sum_equiv (classFiber hB)
    intro x; rfl
  have hc : (∑ H : InClass b B, (automorphisms d b H.1 : ℚ)) =
      (Nat.card (Eligible b B) : ℚ) * (∏ i, ((d i).factorial : ℚ)) := by
    exact_mod_cast class_mass (b := b) hB.1
  have same (H : InClass b B) : weight b H.1 = (automorphisms d b H.1 : ℚ) / denominator b B := by
    rw [weight,denom_invariant H.2.1]
  simp_rw [same]
  rw [← Finset.sum_div, hc, denom_card hB]
  obtain ⟨r,hr⟩ := hB.2
  let : Nonempty (Eligible b B) := ⟨⟨r,hr⟩⟩
  have hn : (Nat.card (Eligible b B) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  field_simp

set_option maxHeartbeats 1600000 in
theorem count_profile_classes (d : Fin k → ℕ) (b t : Bool) (c : Option ℕ) :
    (classCount d b t c : ℚ) = labeledSum d b t c := by
  classical
  let L : ℚ := ∏ i, ((d i).factorial : ℚ)
  have hL : L ≠ 0 := by dsimp [L]; positivity
  have raw : labeledSum d b t c = (∑ x : Labeled d t c, weight b x.1) / L := by
    unfold labeledSum
    congr 1
    have hw (G : Graph d) : weight b G = (automorphisms d b G : ℚ) /
        (if b = true then 1 else ({v : Vertex d | profile d G v}.ncard : ℚ)) := by
      cases b <;> simp [weight,denominator]
    simp_rw [← hw]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun x => by simp) _
  rw [raw, ← Fintype.sum_fiberwise (toClass b) (fun x : Labeled d t c => weight b x.1)]
  simp_rw [fiber_sum]
  have hcard : classCount d b t c = Fintype.card (Classes d b t c) :=
    (Nat.card_coe_set_eq _).symm.trans Nat.card_eq_fintype_card
  rw [hcard,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change _ = _ * L / L
  field_simp


end OMA.S_mo_136648

theorem OMA.solution : type_of% @OMA.S_mo_136648.main := by
  intro k d c
  exact ⟨OMA.S_mo_136648.count_profile_classes d true true none,
    OMA.S_mo_136648.count_profile_classes d true true (some c),
    OMA.S_mo_136648.count_profile_classes d false false none⟩
