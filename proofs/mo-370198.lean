import OMAStatements.S_mo_370198

open TopCat TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
open OMA.S_mo_370198

namespace OMA.P_mo_370198

lemma zero_off {Y : Scheme} (T : Y.Modules) (y : Y)
    (hoff : ∀ p : Y, p ≠ y → Subsingleton (T.presheaf.stalk p))
    {V : Y.Opens} (hV : y ∉ V) (t : Γ(T, V)) : t = 0 := by
  apply Presheaf.section_ext ⟨T.presheaf, T.isSheaf⟩
  intro p hp
  letI := hoff p (fun e => hV (e ▸ hp))
  exact Subsingleton.elim _ _

lemma extend_section {Y : Scheme} (T : Y.Modules) (y : Y)
    (hc : IsClosed ({y} : Set Y))
    (hoff : ∀ p : Y, p ≠ y → Subsingleton (T.presheaf.stalk p))
    {V : Y.Opens} (hy : y ∈ V) (t : Γ(T, V)) :
    ∃ q : Γ(T, (⊤ : Y.Opens)), T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op q = t := by
  classical
  let C : Y.Opens := ⟨({y} : Set Y)ᶜ, hc.isOpen_compl⟩
  let W : Bool → Y.Opens := fun b => bif b then C else V
  let f : (b : Bool) → Γ(T, W b)
    | false => t
    | true => 0
  have cover : (⊤ : Y.Opens) ≤ iSup W := by
    intro p _
    rw [Opens.mem_iSup]
    by_cases hp : p = y
    · exact ⟨false, hp.symm ▸ hy⟩
    · exact ⟨true, hp⟩
  have compat : Presheaf.IsCompatible T.presheaf W f := by
    intro i j
    cases i <;> cases j
    · congr 1
    · have h : y ∉ W false ⊓ W true := fun hy' => hy'.2 rfl
      exact (zero_off T y hoff h _).trans (zero_off T y hoff h _).symm
    · have h : y ∉ W true ⊓ W false := fun hy' => hy'.1 rfl
      exact (zero_off T y hoff h _).trans (zero_off T y hoff h _).symm
    · congr 1
  obtain ⟨q, hq, _⟩ :=
    Sheaf.existsUnique_gluing' (⟨T.presheaf, T.isSheaf⟩ : Sheaf Ab Y)
      W ⊤ (fun _ => homOfLE le_top) cover f compat
  exact ⟨q, hq false⟩

lemma restrict_app {Y : Scheme} {M N : Y.Modules} (f : M ⟶ N)
    {V W : Y.Opens} (i : V ⟶ W) (x : Γ(M, W)) :
    N.presheaf.map i.op ((f.app W).hom x) =
      (f.app V).hom (M.presheaf.map i.op x) :=
  (f.mapPresheaf.naturality_apply i.op x).symm

end OMA.P_mo_370198

open OMA.P_mo_370198

theorem OMA.solution : type_of% @OMA.S_mo_370198.main := by
  classical
  intro Y E F G a d y hc U hu hy s hs ha frame hd hq T j hj ht hoff hinj
  obtain ⟨v, hv⟩ := exists_ne (0 : T.presheaf.stalk y)
  obtain ⟨V, hVU, hyV, t, htv⟩ := T.presheaf.exists_le_germ_eq v hy
  obtain ⟨q, hqV⟩ := extend_section T y hc hoff hyV t
  let x : Γ(T, U) := T.presheaf.map (homOfLE le_top).op q
  have hx : x ≠ 0 := by
    intro hx0
    apply hv
    calc
      v = T.presheaf.germ V y hyV t := htv.symm
      _ = T.presheaf.germ ⊤ y (by simp) q := by
        rw [← hqV]
        exact T.presheaf.germ_res_apply (homOfLE (le_top : V ≤ ⊤)) y hyV q
      _ = T.presheaf.germ U y hy x :=
        (T.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) y hy q).symm
      _ = 0 := by
        rw [hx0]
        exact map_zero (T.presheaf.germ U y hy).hom
  let z : Γ(F, U) := (a.app U).hom ((j.app U).hom x)
  let i : Y.basicOpen s ⟶ U := homOfLE (Y.basicOpen_le s)
  have hz : F.presheaf.map i.op z = 0 := by
    dsimp [z]
    rw [restrict_app, restrict_app, zero_off T y hoff hs (T.presheaf.map i.op x)]
    simp
  obtain ⟨e, he⟩ := hq s
  have hloc : LocalizedModule.mkLinearMap (Submonoid.powers s) Γ(F, U) z = 0 := by
    rw [← he z]
    change e (F.presheaf.map i.op z) = 0
    rw [hz, map_zero]
  obtain ⟨r, hr⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers s)
      (LocalizedModule.mkLinearMap (Submonoid.powers s) Γ(F, U))).mp hloc
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp r.property
  have hzpow : s ^ n • x = 0 := by
    apply hj
    apply ha
    change a.app U (j.app U (s ^ n • x)) = a.app U (j.app U 0)
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
    change s ^ n • z = (a.app U).hom ((j.app U).hom 0)
    rw [map_zero, map_zero, hn]
    exact hr
  have hw : ∃ w : Γ(T, U), w ≠ 0 ∧ s • w = 0 := by
    clear hz hloc hr hn
    induction n with
    | zero => exact False.elim (hx (by simpa using hzpow))
    | succ n ih =>
      by_cases h : s ^ n • x = 0
      · exact ih h
      · exact ⟨s ^ n • x, h, by rwa [smul_smul, ← pow_succ']⟩
  obtain ⟨w, hw, hsw⟩ := hw
  obtain ⟨b, hb⟩ := extend_section T y hc hoff hy w
  let D := j ≫ a ≫ d
  have hD : (D.app ⊤).hom b = 0 := by
    apply Presheaf.section_ext ⟨G.presheaf, G.isSheaf⟩
    intro p hp
    by_cases hpU : p ∈ U
    · apply G.presheaf.germ_ext U hpU (homOfLE le_top) (homOfLE le_top)
      change G.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ((D.app ⊤).hom b) = _
      rw [restrict_app, hb]
      have hdw : (d.app U).hom ((a.app U).hom ((j.app U).hom w)) = 0 := by
        apply frame.injective
        rw [hd, map_zero]
        change s • a.app U (j.app U w) = 0
        rw [← Scheme.Modules.Hom.app_smul, ← Scheme.Modules.Hom.app_smul]
        change (a.app U).hom ((j.app U).hom (s • w)) = 0
        rw [hsw, map_zero, map_zero]
      change (d.app U).hom ((a.app U).hom ((j.app U).hom w)) =
        (G.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom 0
      rw [hdw, map_zero]
    · let C : Y.Opens := ⟨({y} : Set Y)ᶜ, hc.isOpen_compl⟩
      have hpC : p ∈ C := fun h => hpU ((show p = y from h).symm ▸ hy)
      apply G.presheaf.germ_ext C hpC (homOfLE le_top) (homOfLE le_top)
      change G.presheaf.map (homOfLE (le_top : C ≤ ⊤)).op ((D.app ⊤).hom b) =
        (G.presheaf.map (homOfLE (le_top : C ≤ ⊤)).op).hom 0
      rw [restrict_app, zero_off T y hoff (show y ∉ C from fun h => h rfl)
        (T.presheaf.map (homOfLE (le_top : C ≤ ⊤)).op b)]
      rw [map_zero, map_zero]
  have hglobal : (d.app ⊤).hom ((a.app ⊤).hom ((j.app ⊤).hom b)) = (d.app ⊤).hom 0 := by
    rw [map_zero]
    exact hD
  have hlocal : F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      ((a.app ⊤).hom ((j.app ⊤).hom b)) = 0 := by
    rw [hinj hglobal]
    exact map_zero (F.presheaf.map _).hom
  rw [restrict_app, restrict_app, hb] at hlocal
  apply hw
  apply hj
  apply ha
  rw [map_zero, map_zero]
  exact hlocal
