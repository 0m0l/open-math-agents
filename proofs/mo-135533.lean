import OMAStatements.S_mo_135533
import Mathlib

open CategoryTheory CategoryTheory.Limits Pretriangulated OMA.S_mo_135533

namespace OMA_Helpers

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (H : C ⥤ AddCommGrpCat) {F cofib : ℤ → C}
  (f : ∀ q : ℤ, F (q + 1) ⟶ F q) (g : ∀ q : ℤ, F q ⟶ cofib q)
  (h : ∀ q : ℤ, cofib q ⟶ (F (q + 1))⟦(1 : ℤ)⟧)

lemma exI [H.IsHomological] (hT : ∀ q : ℤ, Triangle.mk (f q) (g q) (h q) ∈ distTriang C) (p q : ℤ)
    (z : H.obj ((F q)⟦p⟧)) : jMap H g p q z = 0 ↔ ∃ w, iMap H f p q w = z := by
  letI : H.ShiftSequence ℤ := Functor.ShiftSequence.tautological H ℤ
  have e := H.homologySequence_exact₂ _ (hT q) p
  constructor
  · intro hz
    exact (ShortComplex.ab_exact_iff _).1 e z hz
  · rintro ⟨w, rfl⟩
    exact ConcreteCategory.congr_hom (H.homologySequence_comp _ (hT q) p) w

lemma kMor_eq (p q : ℤ) : 
    letI : H.ShiftSequence ℤ := Functor.ShiftSequence.tautological H ℤ
    H.map (kMor h p q) = H.homologySequenceδ (Triangle.mk (f q) (g q) (h q)) p (p+1) rfl := by
  letI : H.ShiftSequence ℤ := Functor.ShiftSequence.tautological H ℤ
  dsimp [Functor.homologySequenceδ, Functor.shiftMap, kMor]
  rw [shiftFunctorComm_eq C 1 p (p+1) (by omega)]
  simp [Functor.shiftIso, Functor.ShiftSequence.tautological, Functor.shift]
  erw [Category.id_comp]
  rfl

lemma exK [H.IsHomological] (hT : ∀ q : ℤ, Triangle.mk (f q) (g q) (h q) ∈ distTriang C) (p q : ℤ)
    (x : H.obj ((cofib q)⟦p⟧)) : kMap H h p q x = 0 ↔ ∃ w, jMap H g p q w = x := by
  letI : H.ShiftSequence ℤ := Functor.ShiftSequence.tautological H ℤ
  have e := H.homologySequence_exact₃ _ (hT q) p (p+1) rfl
  unfold kMap
  rw [kMor_eq H f g h]
  constructor
  · intro hz
    exact (ShortComplex.ab_exact_iff _).1 e x hz
  · rintro ⟨w, rfl⟩
    exact ConcreteCategory.congr_hom (H.comp_homologySequenceδ _ (hT q) p (p+1) rfl) w

lemma exD [H.IsHomological] (hT : ∀ q : ℤ, Triangle.mk (f q) (g q) (h q) ∈ distTriang C) (p q : ℤ)
    (y : H.obj ((F (q+1))⟦p+1⟧)) : iMap H f (p+1) q y = 0 ↔ ∃ x, kMap H h p q x = y := by
  letI : H.ShiftSequence ℤ := Functor.ShiftSequence.tautological H ℤ
  have e := H.homologySequence_exact₁ _ (hT q) p (p+1) rfl
  unfold kMap
  rw [kMor_eq H f g h]
  constructor
  · intro hz
    exact (ShortComplex.ab_exact_iff _).1 e y hz
  · rintro ⟨w, rfl⟩
    exact ConcreteCategory.congr_hom (H.homologySequenceδ_comp _ (hT q) p (p+1) rfl) w

/-- transport -/
noncomputable def tr (F : ℤ → C) (p : ℤ) {q q' : ℤ} (e : q' = q) :
    H.obj ((F q')⟦p⟧) →+ H.obj ((F q)⟦p⟧) := (H.map (eqToHom (by rw [e]))).hom

lemma tr_rfl (p q : ℤ) (e : q = q) (y : H.obj ((F q)⟦p⟧)) : tr H F p e y = y := by
  simp [tr]

/-- iterate -/
noncomputable def J (p : ℤ) (m : ℕ) (q q' : ℤ) (e : q' = q + m) :
    H.obj ((F q')⟦p⟧) →+ H.obj ((F q)⟦p⟧) := (iPow H f p m q).comp (tr H F p e)

lemma J_zero (p q : ℤ) (e : q = q + (0:ℕ)) (y : H.obj ((F q)⟦p⟧)) : J H f p 0 q q e y = y := by
  simp only [J, iPow, tr, AddMonoidHom.comp_apply]
  rw [← AddCommGrpCat.comp_apply, ← H.map_comp]
  simp

lemma J_succ' (p : ℤ) (m : ℕ) (q q' : ℤ) (e : q' + 1 = q + (m+1:ℕ)) (e' : q' = q + m)
    (y : H.obj ((F (q'+1))⟦p⟧)) :
    J H f p (m+1) q (q'+1) e y = J H f p m q q' e' (iMap H f p q' y) := by
  subst e'
  simp only [J, iPow, AddMonoidHom.comp_apply, tr_rfl]
  congr 2
  simp only [tr]
  rw [← AddCommGrpCat.comp_apply, ← H.map_comp]
  simp

lemma J_succ (p : ℤ) (m : ℕ) : ∀ (q q' : ℤ) (e : q' = q + (m+1:ℕ)) (e' : q' = q + 1 + m)
    (y : H.obj ((F q')⟦p⟧)),
    J H f p (m+1) q q' e y = iMap H f p q (J H f p m (q+1) q' e' y) := by
  induction m with
  | zero =>
    intro q q' e e' y
    obtain rfl : q' = q + 1 := by simpa using e
    rw [J_succ' H f p 0 q q e (by simp), J_zero, J_zero]
  | succ m ih =>
    intro q q' e e' y
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by ring⟩
    rw [J_succ' H f p (m+1) q r e (by push_cast at *; omega), 
      J_succ' H f p m (q+1) r e' (by push_cast at *; omega), ih]

lemma memZ (m : ℕ) (p q q' : ℤ) (e : q' = q + 1 + m) (x : H.obj ((cofib q)⟦p⟧)) :
    x ∈ ZSub H f h m p q ↔ ∃ y, J H f (p+1) m (q+1) q' e y = kMap H h p q x := by
  subst e
  simp only [ZSub, AddSubgroup.mem_comap, AddMonoidHom.mem_range, J, AddMonoidHom.comp_apply, tr_rfl]

lemma memB (m : ℕ) (p q q' : ℤ) (e : q = q' + m) (x : H.obj ((cofib q)⟦p⟧)) :
    x ∈ BSub H f g m p q ↔ ∃ z, J H f p m q' q e z = 0 ∧ jMap H g p q z = x := by
  obtain rfl : q' = q - m := by omega
  have h1 : ∀ (r : ℤ) (e1 : r = q) (e2 : q = r) (z : H.obj ((F r)⟦p⟧)), 
      tr H F p e2 (tr H F p e1 z) = z := by
    intro r e1 e2 z; subst e1; simp [tr_rfl]
  have h2 : ∀ (r : ℤ) (e1 : r = q) (e2 : q = r) (z : H.obj ((F q)⟦p⟧)), 
      tr H F p e1 (tr H F p e2 z) = z := by
    intro r e1 e2 z; subst e1; simp [tr_rfl]
  change (x ∈ ((iPow H f p m (q - m)).ker.map (tr H F p (show q - m + m = q by omega))).map
    (jMap H g p q)) ↔ _
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker, J, AddMonoidHom.comp_apply]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, by rw [h1]; exact hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨_, hz, h2 _ _ _ _⟩, rfl⟩

section
variable [H.IsHomological] (hT : ∀ q : ℤ, Triangle.mk (f q) (g q) (h q) ∈ distTriang C)
include hT

lemma jZ (m : ℕ) (p q : ℤ) (y : H.obj ((F q)⟦p⟧)) : jMap H g p q y ∈ ZSub H f h m p q :=
  (memZ H f h m p q _ rfl _).2 ⟨0, by rw [map_zero, (exK H f g h hT p q _).2 ⟨y, rfl⟩]⟩

lemma BZ (m : ℕ) (p q : ℤ) : BSub H f g m p q ≤ ZSub H f h m p q := by
  intro x hx
  obtain ⟨z, -, rfl⟩ := (memB H f g m p q (q-m) (by omega) x).1 hx
  exact jZ H f g h hT m p q z

lemma dex (m : ℕ) (p q : ℤ) (x : ZSub H f h m p q) :
    ∃ y, J H f (p+1) m (q+1) (q+(m+1)) (by ring) y = kMap H h p q x.1 :=
  (memZ H f h m p q _ _ x.1).1 x.2

lemma dwd (m : ℕ) (p q : ℤ) (y y' : H.obj ((F (q+(m+1)))⟦p+1⟧))
    (hy : J H f (p+1) m (q+1) (q+(m+1)) (by ring) y = J H f (p+1) m (q+1) (q+(m+1)) (by ring) y') :
    (QuotientAddGroup.mk ⟨jMap H g (p+1) (q+(m+1)) y, jZ H f g h hT m _ _ y⟩ :
      EPage H f g h m (p+1) (q+(m+1))) =
    QuotientAddGroup.mk ⟨jMap H g (p+1) (q+(m+1)) y', jZ H f g h hT m _ _ y'⟩ := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf]
  exact (memB H f g m _ _ (q+1) (by ring) _).2 ⟨y - y', by rw [map_sub, hy, sub_self], map_sub _ _ _⟩

lemma dexists (m : ℕ) (p q : ℤ) : 
    ∃ d : EPage H f g h m p q →+ EPage H f g h m (p + 1) (q + (m + 1)), 
      ∀ (x : ZSub H f h m p q) (y : H.obj ((F (q + (m + 1)))⟦p + 1⟧)),
        J H f (p+1) m (q+1) (q+(m+1)) (by ring) y = kMap H h p q x.1 → 
        d (QuotientAddGroup.mk x) = 
          QuotientAddGroup.mk ⟨jMap H g (p+1) (q+(m+1)) y, jZ H f g h hT m _ _ y⟩ := by
  choose c hc using dex H f g h hT m p q
  let d0 : ZSub H f h m p q →+ EPage H f g h m (p + 1) (q + (m + 1)) := 
    AddMonoidHom.mk' (fun x => QuotientAddGroup.mk 
      ⟨jMap H g (p+1) (q+(m+1)) (c x), jZ H f g h hT m _ _ _⟩) (by
        intro a b
        rw [dwd H f g h hT m p q (c (a+b)) (c a + c b) 
          (by rw [map_add, hc, hc, hc, AddSubgroup.coe_add, map_add])]
        rw [← QuotientAddGroup.mk_add]
        congr 1
        exact Subtype.ext (map_add _ _ _))
  have hd0 : ∀ (x : ZSub H f h m p q) (y : H.obj ((F (q + (m + 1)))⟦p + 1⟧)),
        J H f (p+1) m (q+1) (q+(m+1)) (by ring) y = kMap H h p q x.1 → 
        d0 x = QuotientAddGroup.mk ⟨jMap H g (p+1) (q+(m+1)) y, jZ H f g h hT m _ _ y⟩ := by
    intro x y hy
    exact dwd H f g h hT m p q _ _ (by rw [hc, hy])
  refine ⟨QuotientAddGroup.lift _ d0 ?_, fun x y hy => hd0 x y hy⟩
  intro x hx
  rw [AddSubgroup.mem_addSubgroupOf] at hx
  obtain ⟨z, -, hz⟩ := (memB H f g m p q (q-m) (by omega) _).1 hx
  rw [AddMonoidHom.mem_ker, hd0 x 0 (by rw [map_zero, (exK H f g h hT p q _).2 ⟨z, hz⟩]),
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  simp only [map_zero]
  exact zero_mem _

lemma ZZ (m : ℕ) (p q : ℤ) : ZSub H f h (m+1) p q ≤ ZSub H f h m p q := by
  intro x hx
  obtain ⟨y, hy⟩ := (memZ H f h (m+1) p q (q+1+m+1) (by push_cast; ring) x).1 hx
  rw [J_succ' H f _ m _ _ _ rfl] at hy
  exact (memZ H f h m p q _ rfl x).2 ⟨_, hy⟩

omit [H.IsHomological] hT in
lemma BB (m : ℕ) (p q : ℤ) : BSub H f g m p q ≤ BSub H f g (m+1) p q := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := (memB H f g m p q (q-m-1+1) (by ring) x).1 hx
  exact (memB H f g (m+1) p q (q-m-1) (by push_cast; ring) x).2 
    ⟨y, by rw [J_succ H f p m _ _ _ (by ring), hy, map_zero], hx⟩

lemma kerd (m : ℕ) (p q : ℤ) (d : EPage H f g h m p q →+ EPage H f g h m (p + 1) (q + (m + 1)))
    (hd : ∀ (x : ZSub H f h m p q) (y : H.obj ((F (q + (m + 1)))⟦p + 1⟧)),
        J H f (p+1) m (q+1) (q+(m+1)) (by ring) y = kMap H h p q x.1 → 
        d (QuotientAddGroup.mk x) = 
          QuotientAddGroup.mk ⟨jMap H g (p+1) (q+(m+1)) y, jZ H f g h hT m _ _ y⟩)
    (x : ZSub H f h m p q) : d (QuotientAddGroup.mk x) = 0 ↔ x.1 ∈ ZSub H f h (m+1) p q := by
  rw [memZ H f h (m+1) p q (q+(m+1)+1) (by push_cast; ring)]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := dex H f g h hT m p q x
    rw [hd x y hy, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨z, hz, hzy⟩ := (memB H f g m _ _ (q+1) (by ring) _).1 hx
    obtain ⟨w, hw⟩ := (exI H f g h hT _ _ (y - z)).1 (by rw [map_sub, hzy, sub_self])
    exact ⟨w, by rw [J_succ' H f _ m _ _ _ (by ring), hw, map_sub, hy, hz, sub_zero]⟩
  · rintro ⟨w, hw⟩
    rw [J_succ' H f _ m _ _ _ (by ring)] at hw
    rw [hd x _ hw, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    simp only [(exI H f g h hT _ _ _).2 ⟨w, rfl⟩]
    exact zero_mem _

lemma phi (m : ℕ) (p q : ℤ) (d : EPage H f g h m p q →+ EPage H f g h m (p + 1) (q + (m + 1)))
    (hd : ∀ (x : ZSub H f h m p q) (y : H.obj ((F (q + (m + 1)))⟦p + 1⟧)),
        J H f (p+1) m (q+1) (q+(m+1)) (by ring) y = kMap H h p q x.1 → 
        d (QuotientAddGroup.mk x) = 
          QuotientAddGroup.mk ⟨jMap H g (p+1) (q+(m+1)) y, jZ H f g h hT m _ _ y⟩) :
    ∃ φ : d.ker →+ EPage H f g h (m + 1) p q, Function.Surjective φ ∧ 
      ∀ (u : d.ker) (x : ZSub H f h m p q), u.1 = QuotientAddGroup.mk x → 
        (φ u = 0 ↔ x.1 ∈ BSub H f g (m+1) p q) := by
  have hex : ∀ u : d.ker, ∃ x : ZSub H f h (m+1) p q, 
      u.1 = QuotientAddGroup.mk ⟨x.1, ZZ H f g h hT m p q x.2⟩ := by
    rintro ⟨u, hu⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
    exact ⟨⟨x.1, (kerd H f g h hT m p q d hd x).1 hu⟩, rfl⟩
  choose c hc using hex
  have hw : ∀ (u : d.ker) (x : ZSub H f h m p q), u.1 = QuotientAddGroup.mk x → 
      (c u).1 - x.1 ∈ BSub H f g (m+1) p q := by
    intro u x hx
    rw [hc u, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf] at hx
    exact BB H f g m p q hx
  refine ⟨AddMonoidHom.mk' (fun u => QuotientAddGroup.mk (c u)) ?_, ?_, ?_⟩
  · intro a b
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf]
    exact hw (a+b) (⟨(c a).1, ZZ H f g h hT m p q (c a).2⟩ + ⟨(c b).1, ZZ H f g h hT m p q (c b).2⟩)
      (by rw [QuotientAddGroup.mk_add, ← hc, ← hc]; rfl)
  · intro v
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
    refine ⟨⟨QuotientAddGroup.mk ⟨x.1, ZZ H f g h hT m p q x.2⟩, 
      (kerd H f g h hT m p q d hd _).2 x.2⟩, ?_⟩
    change QuotientAddGroup.mk (c _) = _
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf]
    exact hw _ ⟨x.1, ZZ H f g h hT m p q x.2⟩ rfl
  · intro u x hx
    change QuotientAddGroup.mk (c _) = _ ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    have := hw u x hx
    constructor
    · intro h1
      simpa using sub_mem h1 this
    · intro h1
      simpa using add_mem this h1

lemma imd (m : ℕ) (p q : ℤ) (d : EPage H f g h m p q →+ EPage H f g h m (p + 1) (q + (m + 1)))
    (hd : ∀ (x : ZSub H f h m p q) (y : H.obj ((F (q + (m + 1)))⟦p + 1⟧)),
        J H f (p+1) m (q+1) (q+(m+1)) (by ring) y = kMap H h p q x.1 → 
        d (QuotientAddGroup.mk x) = 
          QuotientAddGroup.mk ⟨jMap H g (p+1) (q+(m+1)) y, jZ H f g h hT m _ _ y⟩)
    (x : ZSub H f h m (p+1) (q+(m+1))) : 
    x.1 ∈ BSub H f g (m+1) (p+1) (q+(m+1)) ↔ ∃ v, d v = QuotientAddGroup.mk x := by
  rw [memB H f g (m+1) _ _ q (by push_cast; ring)]
  constructor
  · rintro ⟨z, hz, hx⟩
    rw [J_succ H f _ m _ _ _ (by ring)] at hz
    obtain ⟨v, hv⟩ := (exD H f g h hT p q _).1 hz
    refine ⟨QuotientAddGroup.mk ⟨v, (memZ H f h m p q _ _ v).2 ⟨z, hv.symm⟩⟩, ?_⟩
    rw [hd _ z hv.symm]
    congr 1
    exact Subtype.ext hx
  · rintro ⟨v, hv⟩
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨y, hy⟩ := dex H f g h hT m p q v
    rw [hd v y hy, eq_comm, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf] at hv
    obtain ⟨z, hz, hzx⟩ := (memB H f g m _ _ (q+1) (by ring) _).1 hv
    refine ⟨z + y, ?_, ?_⟩
    · rw [J_succ H f _ m _ _ _ (by ring), map_add, hz, zero_add, hy]
      exact (exD H f g h hT p q _).2 ⟨_, rfl⟩
    · rw [map_add, hzx]
      simp

end

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_135533.main := by
  intro C _ _ _ _ _ _ H _ F cofib f g h hT
  refine ⟨fun p q => ⟨?_, ?_⟩, BZ H f g h hT, ?_⟩
  · rw [eq_top_iff]
    intro x _
    exact (memZ H f h 0 p q (q+1) (by simp) x).2 ⟨_, J_zero H f _ _ _ _⟩
  · rw [eq_bot_iff]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := (memB H f g 0 p q q (by simp) x).1 hx
    rw [J_zero] at hz
    rw [hz, map_zero]
    exact zero_mem _
  choose d hd using dexists H f g h hT
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro m p q x y hy hx'
    exact hd m p q x y hy
  · intro p q x hx hx'
    have h0 := hd 0 p q ⟨x, hx⟩ (kMap H h p q x) (J_zero H f (p+1) (q+1) (by simp) _)
    rw [h0]
    congr 1
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom (H.map_comp (kMor h p q) ((g (q + 1))⟦p + 1⟧')) x).symm
  · intro m p q u
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨y, hy⟩ := dex H f g h hT m p q x
    rw [hd m p q x y hy, kerd H f g h hT m _ _ _ (hd m _ _)]
    exact jZ H f g h hT _ _ _ _
  · intro m p q
    obtain ⟨φ, hφ, hk⟩ := phi H f g h hT m p q (d m p q) (hd m p q)
    refine ⟨φ, hφ, fun u => ?_⟩
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective u.1
    rw [hk u x hx.symm, ← hx]
    have key : ∀ (p0 q0 : ℤ) (hp : p0 + 1 = p) (hq : q0 + (m+1) = q),
        (x.1 ∈ BSub H f g (m+1) p q ↔ ∃ v : EPage H f g h m p0 q0, 
          castEPage H f g h hp hq (d m p0 q0 v) = QuotientAddGroup.mk x) := by
      intro p0 q0 hp hq
      subst hp
      subst hq
      exact imd H f g h hT m p0 q0 (d m p0 q0) (hd m p0 q0) x
    exact key _ _ _ _
