import OMAStatements.S_mo_160690

open OMA.S_mo_160690

namespace OMA.P_mo_160690

section
variable {X : TwoTruncatedQuasicat}

theorem arrow_ext {x y : X.S0} {a b : Arrow1 X x y} (h : a.edge = b.edge) : a = b := by
  cases a; cases b; cases h; rfl

theorem cell_ext {x y : X.S0} {f g : Arrow1 X x y} {a b : Cell2 X f g}
    (h : a.simp = b.simp) : a = b := by
  cases a; cases b; cases h; rfl

def dd (y : X.S0) : X.S2 := X.s1_0 (X.s0_0 y)

theorem dd_d0 (y : X.S0) : X.d2_0 (dd y) = X.s0_0 y := X.d2_0_s1_0 _
theorem dd_d1 (y : X.S0) : X.d2_1 (dd y) = X.s0_0 y := X.d2_1_s1_0 _
theorem dd_d2 (y : X.S0) : X.d2_2 (dd y) = X.s0_0 y := by
  unfold dd; rw [X.d2_2_s1_0, X.d1_1_s0_0]

def vid {x y : X.S0} (f : Arrow1 X x y) : Cell2 X f f :=
  ⟨X.s1_1 f.edge, X.d2_2_s1_1 _, X.d2_1_s1_1 _, by rw [X.d2_0_s1_1, f.tgt]⟩

def vfill {x y : X.S0} {f g h : Arrow1 X x y} (b : Cell2 X g h) (a : Cell2 X f g) : X.S3 :=
  X.fill3_2 (dd y) b.simp a.simp (by rw [b.deg_edge, dd_d0]) (by rw [a.deg_edge, dd_d2])
    (by rw [a.tgt_edge, b.src_edge])

theorem vfill_d0 {x y : X.S0} {f g h : Arrow1 X x y} (b : Cell2 X g h) (a : Cell2 X f g) :
    X.d3_0 (vfill b a) = dd y := X.fill3_2_d0 _ _ _ _ _ _
theorem vfill_d1 {x y : X.S0} {f g h : Arrow1 X x y} (b : Cell2 X g h) (a : Cell2 X f g) :
    X.d3_1 (vfill b a) = b.simp := X.fill3_2_d1 _ _ _ _ _ _
theorem vfill_d3 {x y : X.S0} {f g h : Arrow1 X x y} (b : Cell2 X g h) (a : Cell2 X f g) :
    X.d3_3 (vfill b a) = a.simp := X.fill3_2_d3 _ _ _ _ _ _

def vcomp {x y : X.S0} {f g h : Arrow1 X x y} (b : Cell2 X g h) (a : Cell2 X f g) :
    Cell2 X f h :=
  ⟨X.d3_2 (vfill b a), by rw [← X.d2_2_d3_3, vfill_d3, a.src_edge],
    by rw [X.d2_1_d3_2, vfill_d1, b.tgt_edge], by rw [X.d2_0_d3_2, vfill_d0, dd_d1]⟩

theorem vcomp_char {x y : X.S0} {f g h : Arrow1 X x y} (b : Cell2 X g h) (a : Cell2 X f g)
    {θ : X.S3} (h0 : X.d3_0 θ = dd y) (h1 : X.d3_1 θ = b.simp) (h3 : X.d3_3 θ = a.simp) :
    (vcomp b a).simp = X.d3_2 θ := by
  have := X.fill3_2_uniq (vfill b a) θ ((vfill_d0 b a).trans h0.symm)
    ((vfill_d1 b a).trans h1.symm) ((vfill_d3 b a).trans h3.symm)
  show X.d3_2 (vfill b a) = _
  rw [this]

theorem vid_comp {x y : X.S0} {f g : Arrow1 X x y} (a : Cell2 X f g) : vcomp (vid g) a = a := by
  apply cell_ext
  refine (vcomp_char (θ := X.s2_2 a.simp) (vid g) a ?_ ?_ (X.d3_3_s2_2 _)).trans (X.d3_2_s2_2 _)
  · rw [X.d3_0_s2_2, a.deg_edge]; exact X.s1_1_s0_0 y
  · rw [X.d3_1_s2_2, a.tgt_edge]; rfl

theorem vcomp_vid {x y : X.S0} {f g : Arrow1 X x y} (b : Cell2 X f g) : vcomp b (vid f) = b := by
  apply cell_ext
  refine (vcomp_char (θ := X.s2_1 b.simp) b (vid f) ?_ (X.d3_1_s2_1 _) ?_).trans (X.d3_2_s2_1 _)
  · rw [X.d3_0_s2_1, b.deg_edge]; rfl
  · rw [X.d3_3_s2_1, b.src_edge]; rfl

theorem vassoc {x y : X.S0} {f g h i : Arrow1 X x y} (c : Cell2 X h i) (b : Cell2 X g h)
    (a : Cell2 X f g) : vcomp (vcomp c b) a = vcomp c (vcomp b a) := by
  obtain ⟨θ2, h0, h1, h2, h3⟩ := X.horn4_2_fill (X.s2_0 (dd y)) (vfill c b)
    (vfill (vcomp c b) a) (vfill b a)
    (by rw [vfill_d0, X.d3_0_s2_0])
    (by rw [vfill_d0, X.d3_2_s2_0, dd_d1]; rfl)
    (by rw [vfill_d0, X.d3_3_s2_0, dd_d2]; rfl)
    (vfill_d1 _ _)
    ((vfill_d1 _ _).trans (vfill_d3 _ _).symm)
    ((vfill_d3 _ _).trans (vfill_d3 _ _).symm)
  apply cell_ext
  exact h2.symm.trans (vcomp_char c (vcomp b a) (h0.trans (X.d3_1_s2_0 _))
    (h1.trans (vfill_d1 _ _)) h3).symm

def ifill {x y : X.S0} {f g : Arrow1 X x y} (a : Cell2 X f g) : X.S3 :=
  X.fill3_1 (dd y) (vid f).simp a.simp ((vid f).deg_edge.trans (dd_d1 y).symm)
    (a.deg_edge.trans (dd_d2 y).symm) (a.src_edge.trans (vid f).src_edge.symm)

theorem ifill_d0 {x y : X.S0} {f g : Arrow1 X x y} (a : Cell2 X f g) :
    X.d3_0 (ifill a) = dd y := X.fill3_1_d0 _ _ _ _ _ _
theorem ifill_d2 {x y : X.S0} {f g : Arrow1 X x y} (a : Cell2 X f g) :
    X.d3_2 (ifill a) = (vid f).simp := X.fill3_1_d2 _ _ _ _ _ _
theorem ifill_d3 {x y : X.S0} {f g : Arrow1 X x y} (a : Cell2 X f g) :
    X.d3_3 (ifill a) = a.simp := X.fill3_1_d3 _ _ _ _ _ _

def vinv {x y : X.S0} {f g : Arrow1 X x y} (a : Cell2 X f g) : Cell2 X g f :=
  ⟨X.d3_1 (ifill a), by rw [← X.d2_1_d3_3, ifill_d3]; exact a.tgt_edge,
    by rw [← X.d2_1_d3_2, ifill_d2]; exact (vid f).tgt_edge,
    by rw [X.d2_0_d3_1, ifill_d0]; exact dd_d0 y⟩

theorem vinv_comp {x y : X.S0} {f g : Arrow1 X x y} (a : Cell2 X f g) :
    vcomp (vinv a) a = vid f :=
  cell_ext ((vcomp_char (vinv a) a (ifill_d0 a) rfl (ifill_d3 a)).trans (ifill_d2 a))

theorem vcomp_vinv {x y : X.S0} {f g : Arrow1 X x y} (a : Cell2 X f g) :
    vcomp a (vinv a) = vid g := by
  have e : a = vinv (vinv a) := by
    calc a = vcomp (vid g) a := (vid_comp a).symm
    _ = vcomp (vcomp (vinv (vinv a)) (vinv a)) a := by rw [vinv_comp]
    _ = vcomp (vinv (vinv a)) (vcomp (vinv a) a) := vassoc _ _ _
    _ = vinv (vinv a) := by rw [vinv_comp, vcomp_vid]
  exact (congrArg (fun t => vcomp t (vinv a)) e).trans (vinv_comp (vinv a))

def Conn {x y : X.S0} (a b : Arrow1 X x y) : Prop := Nonempty (Cell2 X a b)

theorem conn_of_eq {x y : X.S0} {a b : Arrow1 X x y} (h : a = b) : Conn a b := by
  subst h; exact ⟨vid a⟩

theorem conn_symm {x y : X.S0} {a b : Arrow1 X x y} (h : Conn a b) : Conn b a :=
  let ⟨c⟩ := h; ⟨vinv c⟩

theorem conn_trans {x y : X.S0} {a b c : Arrow1 X x y} (h1 : Conn a b) (h2 : Conn b c) :
    Conn a c :=
  let ⟨u⟩ := h1; let ⟨v⟩ := h2; ⟨vcomp v u⟩

noncomputable def root {x y : X.S0} (a : Arrow1 X x y) : Arrow1 X x y :=
  @Classical.epsilon _ ⟨a⟩ (fun b => Conn b a)

theorem root_conn {x y : X.S0} (a : Arrow1 X x y) : Conn (root a) a :=
  @Classical.epsilon_spec _ (fun b => Conn b a) ⟨a, ⟨vid a⟩⟩

theorem root_eq {x y : X.S0} {a b : Arrow1 X x y} (h : Conn a b) : root a = root b := by
  have : (fun c => Conn c a) = (fun c => Conn c b) :=
    funext fun c => propext ⟨fun hc => conn_trans hc h, fun hc => conn_trans hc (conn_symm h)⟩
  unfold root
  rw [this]

noncomputable def T {x y : X.S0} (ρ a : Arrow1 X x y) (h : Conn ρ a) : Cell2 X ρ a :=
  Classical.choice h

noncomputable def cc {x y : X.S0} (a b : Arrow1 X x y) (h : Conn a b) : Cell2 X a b :=
  vcomp (T (root b) b (root_conn b)) (vinv (T (root b) a (conn_trans (root_conn b) (conn_symm h))))

theorem cc_eq {x y : X.S0} {a b : Arrow1 X x y} (h : Conn a b) (ρ : Arrow1 X x y)
    (hρ : root b = ρ) (p : Conn ρ b) (q : Conn ρ a) :
    cc a b h = vcomp (T ρ b p) (vinv (T ρ a q)) := by
  subst hρ; rfl

theorem cc_self {x y : X.S0} (a : Arrow1 X x y) (h : Conn a a) : cc a a h = vid a :=
  vcomp_vinv _

theorem alg {x y : X.S0} {r a b c : Arrow1 X x y} (u : Cell2 X r c) (v : Cell2 X r b)
    (w : Cell2 X r a) : vcomp (vcomp u (vinv v)) (vcomp v (vinv w)) = vcomp u (vinv w) := by
  rw [vassoc, ← vassoc (vinv v) v (vinv w), vinv_comp, vid_comp]

theorem cc_trans {x y : X.S0} {a b c : Arrow1 X x y} (h1 : Conn a b) (h2 : Conn b c)
    (h3 : Conn a c) : vcomp (cc b c h2) (cc a b h1) = cc a c h3 := by
  have e1 := cc_eq h1 (root c) (root_eq h2) (conn_trans (root_conn c) (conn_symm h2))
    (conn_trans (root_conn c) (conn_symm h3))
  have e2 := cc_eq h2 (root c) rfl (root_conn c) (conn_trans (root_conn c) (conn_symm h2))
  have e3 := cc_eq h3 (root c) rfl (root_conn c) (conn_trans (root_conn c) (conn_symm h3))
  rw [e1, e2, e3, alg]

theorem hconn {x y z : X.S0} (σ₁ σ₂ : CompSpec X x y z) :
    Conn σ₁.edge12 σ₂.edge12 → Conn σ₁.edge01 σ₂.edge01 → Conn σ₁.edge02 σ₂.edge02 := by
  rintro ⟨b⟩ ⟨a⟩
  have ha1 : X.d2_2 a.simp = X.d2_2 σ₁.simp := a.src_edge
  have ha2 : X.d2_1 a.simp = X.d2_2 σ₂.simp := a.tgt_edge
  have ha0 : X.d2_0 a.simp = X.s0_0 y := a.deg_edge
  have hb2 : X.d2_2 b.simp = X.d2_0 σ₁.simp := b.src_edge
  have hb1 : X.d2_1 b.simp = X.d2_0 σ₂.simp := b.tgt_edge
  have hb0 : X.d2_0 b.simp = X.s0_0 z := b.deg_edge
  have hs : X.d1_1 (X.d2_0 σ₂.simp) = y := σ₂.edge12.src
  obtain ⟨θA, hθ0, hθ1, hθ3⟩ : ∃ θ : X.S3, X.d3_0 θ = X.s1_0 (X.d2_0 σ₂.simp) ∧
      X.d3_1 θ = σ₂.simp ∧ X.d3_3 θ = a.simp :=
    ⟨X.fill3_2 (X.s1_0 (X.d2_0 σ₂.simp)) σ₂.simp a.simp (X.d2_0_s1_0 _).symm
      (by rw [ha0, X.d2_2_s1_0, hs]) ha2, X.fill3_2_d0 _ _ _ _ _ _,
      X.fill3_2_d1 _ _ _ _ _ _, X.fill3_2_d3 _ _ _ _ _ _⟩
  have hρ0 : X.d2_0 (X.d3_2 θA) = X.d2_0 σ₂.simp := by
    rw [X.d2_0_d3_2, hθ0, X.d2_1_s1_0]
  have hρ1 : X.d2_1 (X.d3_2 θA) = X.d2_1 σ₂.simp := by rw [X.d2_1_d3_2, hθ1]
  have hρ2 : X.d2_2 (X.d3_2 θA) = X.d2_2 σ₁.simp := by rw [← X.d2_2_d3_3, hθ3, ha1]
  obtain ⟨θB, hB0, hB2, hB3⟩ : ∃ θ : X.S3, X.d3_0 θ = b.simp ∧
      X.d3_2 θ = X.d3_2 θA ∧ X.d3_3 θ = σ₁.simp :=
    ⟨X.fill3_1 b.simp (X.d3_2 θA) σ₁.simp (hρ0.trans hb1.symm) hb2.symm hρ2.symm,
      X.fill3_1_d0 _ _ _ _ _ _, X.fill3_1_d2 _ _ _ _ _ _, X.fill3_1_d3 _ _ _ _ _ _⟩
  refine ⟨⟨X.d3_1 θB, ?_, ?_, ?_⟩⟩
  · show X.d2_2 (X.d3_1 θB) = X.d2_1 σ₁.simp
    rw [← X.d2_1_d3_3, hB3]
  · show X.d2_1 (X.d3_1 θB) = X.d2_1 σ₂.simp
    rw [← X.d2_1_d3_2, hB2, hρ1]
  · rw [X.d2_0_d3_1, hB0, hb0]

end

def HH (X : TwoTruncatedQuasicat) (x y : X.S0) : CatOps (Arrow1 X x y) (Cell2 X) where
  id := vid
  comp := fun b a => vcomp b a
  id_comp := vid_comp
  comp_id := vcomp_vid
  comp_assoc := vassoc

def specOps (X : TwoTruncatedQuasicat) (x y z : X.S0) : CatOps (CompSpec X x y z)
    (fun σ₁ σ₂ => Cell2 X σ₁.edge12 σ₂.edge12 × Cell2 X σ₁.edge01 σ₂.edge01) where
  id σ := (vid _, vid _)
  comp g f := (vcomp g.1 f.1, vcomp g.2 f.2)
  id_comp f := Prod.ext (vid_comp _) (vid_comp _)
  comp_id f := Prod.ext (vcomp_vid _) (vcomp_vid _)
  comp_assoc h g f := Prod.ext (vassoc _ _ _) (vassoc _ _ _)

noncomputable def CC (X : TwoTruncatedQuasicat) (x y z : X.S0) :
    Anafunctor (prodCat (HH X y z).toCat (HH X x y).toCat) (HH X x z).toCat where
  Spec := (specOps X x y z).toCat
  p := { obj := fun σ => (CompSpec.edge12 σ, CompSpec.edge01 σ), map := fun m => m,
         map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  q := { obj := fun σ => CompSpec.edge02 σ,
         map := fun {σ₁ σ₂} m => cc _ _ (hconn σ₁ σ₂ ⟨m.1⟩ ⟨m.2⟩),
         map_id := fun σ => cc_self _ _,
         map_comp := fun _ _ => (cc_trans _ _ _).symm }
  p_ffsurj := {
    surj_obj := fun (a : Arrow1 X y z × Arrow1 X x y) => by
      obtain ⟨σ, h2, h0⟩ := X.horn2_1_exists a.2.edge a.1.edge (a.2.tgt.trans a.1.src.symm)
      refine ⟨⟨σ, ?_, ?_, ?_⟩, ?_⟩
      · rw [h2]; exact a.2.src
      · rw [h2]; exact a.2.tgt
      · rw [h0]; exact a.1.tgt
      · exact Prod.ext (arrow_ext h0) (arrow_ext h2)
    full := fun f => ⟨f, rfl⟩
    faithful := fun _ _ h => h }

noncomputable def iso_of_conn {X : TwoTruncatedQuasicat} {x y : X.S0} {a b : Arrow1 X x y}
    (h : Conn a b) : Iso (HH X x y).toCat a b :=
  ⟨cc a b h, cc b a (conn_symm h), (cc_trans (conn_symm h) h ⟨vid b⟩).trans (cc_self _ _),
    (cc_trans h (conn_symm h) ⟨vid a⟩).trans (cc_self _ _)⟩

theorem ana_iso {A B : Cat} (F : Anafunctor A B) (s₁ s₂ : F.Spec.Obj)
    (e : F.p.obj s₁ = F.p.obj s₂) : Nonempty (Iso B (F.q.obj s₁) (F.q.obj s₂)) := by
  have key : ∀ (a b : A.Obj), a = b → ∃ (u : A.Hom a b) (v : A.Hom b a),
      A.comp u v = A.id b ∧ A.comp v u = A.id a := by
    rintro a _ rfl; exact ⟨A.id a, A.id a, A.id_comp _, A.id_comp _⟩
  obtain ⟨u, v, huv, hvu⟩ := key _ _ e
  obtain ⟨g, hg⟩ := F.p_ffsurj.full u
  obtain ⟨g', hg'⟩ := F.p_ffsurj.full v
  have h1 : F.Spec.comp g g' = F.Spec.id s₂ :=
    F.p_ffsurj.faithful _ _ (by rw [F.p.map_comp, hg, hg', huv, F.p.map_id])
  have h2 : F.Spec.comp g' g = F.Spec.id s₁ :=
    F.p_ffsurj.faithful _ _ (by rw [F.p.map_comp, hg, hg', hvu, F.p.map_id])
  exact ⟨⟨F.q.map g, F.q.map g', by rw [← F.q.map_comp, h1, F.q.map_id],
    by rw [← F.q.map_comp, h2, F.q.map_id]⟩⟩

end OMA.P_mo_160690

open OMA.P_mo_160690 in
theorem OMA.solution : type_of% @OMA.S_mo_160690.main := by
  refine ⟨fun X => ⟨HH X, CC X, fun x y z => ⟨specOps X x y z, rfl⟩,
    fun x y z σ hEq => ⟨rfl, rfl⟩, ?_, ?_⟩, ?_⟩
  · intro x y z w τ₁ τ₂ σ₁ σ₂ e1 e2 e3 e4 e5
    have h1 : X.d2_0 τ₂.simp = X.d2_0 σ₁.simp := congrArg Arrow1.edge e3
    have h2 : X.d2_0 τ₁.simp = X.d2_2 σ₁.simp := congrArg Arrow1.edge e2
    have h3 : X.d2_1 τ₁.simp = X.d2_2 τ₂.simp := (congrArg Arrow1.edge e4).symm
    have e1' : X.d2_2 τ₁.simp = X.d2_2 σ₂.simp := congrArg Arrow1.edge e1
    have e5' : X.d2_0 σ₂.simp = X.d2_1 σ₁.simp := congrArg Arrow1.edge e5
    obtain ⟨θ, hθ0, hθ1, hθ3⟩ : ∃ θ : X.S3, X.d3_0 θ = σ₁.simp ∧ X.d3_1 θ = τ₂.simp ∧
        X.d3_3 θ = τ₁.simp :=
      ⟨X.fill3_2 σ₁.simp τ₂.simp τ₁.simp h1 h2 h3, X.fill3_2_d0 _ _ _ _ _ _,
        X.fill3_2_d1 _ _ _ _ _ _, X.fill3_2_d3 _ _ _ _ _ _⟩
    have hρ0 : X.d2_0 (X.d3_2 θ) = X.d2_1 σ₁.simp := by rw [X.d2_0_d3_2, hθ0]
    have hρ1 : X.d2_1 (X.d3_2 θ) = X.d2_1 τ₂.simp := by rw [X.d2_1_d3_2, hθ1]
    have hρ2 : X.d2_2 (X.d3_2 θ) = X.d2_2 τ₁.simp := by rw [← X.d2_2_d3_3, hθ3]
    let ρ : CompSpec X x y w := ⟨X.d3_2 θ, by rw [hρ2]; exact τ₁.v0, by rw [hρ2]; exact τ₁.v1,
      by rw [hρ0, X.d1_0_d2_1]; exact σ₁.v2⟩
    have e : ρ.edge02 = τ₂.edge02 := arrow_ext hρ1
    have c := hconn ρ σ₂ (conn_of_eq (arrow_ext (hρ0.trans e5'.symm)))
      (conn_of_eq (arrow_ext (hρ2.trans e1')))
    rw [e] at c
    exact ⟨iso_of_conn c⟩
  · intro x y z s₁ s₂
    have hc : ∀ a, Conn (CompSpec.edge02 (s₁.sect.obj a)) (CompSpec.edge02 (s₂.sect.obj a)) :=
      fun a => hconn _ _
        (conn_of_eq ((congrArg Prod.fst (s₁.p_sect_obj a)).trans
          (congrArg Prod.fst (s₂.p_sect_obj a)).symm))
        (conn_of_eq ((congrArg Prod.snd (s₁.p_sect_obj a)).trans
          (congrArg Prod.snd (s₂.p_sect_obj a)).symm))
    refine ⟨⟨fun a => iso_of_conn (hc a), fun {a b} f => ?_⟩⟩
    have hab : Conn (CompSpec.edge02 (s₁.sect.obj a)) (CompSpec.edge02 (s₂.sect.obj b)) :=
      conn_trans (hc a) ⟨(CC X x y z).q.map (s₂.sect.map f)⟩
    have h1 : Conn (CompSpec.edge02 (s₁.sect.obj a)) (CompSpec.edge02 (s₁.sect.obj b)) :=
      ⟨(CC X x y z).q.map (s₁.sect.map f)⟩
    have h2 : Conn (CompSpec.edge02 (s₂.sect.obj a)) (CompSpec.edge02 (s₂.sect.obj b)) :=
      ⟨(CC X x y z).q.map (s₂.sect.map f)⟩
    exact (cc_trans h1 (hc b) hab).trans (cc_trans (hc a) h2 hab).symm
  · intro A x y z g f
    refine ⟨(A.Comp x y z).p_ffsurj.surj_obj (g, f), ?_⟩
    intro σ₁ σ₂ h1 h2
    exact ana_iso _ σ₁ σ₂ (h1.trans h2.symm)
