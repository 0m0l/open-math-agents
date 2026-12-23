import OMAStatements.S_mo_289190

open OMA.S_mo_289190

-- ============================================================================
-- Section 1: SOLForm connectives and CA helpers
-- ============================================================================

private def sNot (φ : SOLForm) : SOLForm := .imp φ .bot
private def sAnd (φ ψ : SOLForm) : SOLForm := sNot (.imp φ (sNot ψ))
private def sOr (φ ψ : SOLForm) : SOLForm := .imp (sNot φ) ψ
private def sIff (φ ψ : SOLForm) : SOLForm := sAnd (.imp φ ψ) (.imp ψ φ)
private def sEx0 (φ : SOLForm) : SOLForm := sNot (.all0 (sNot φ))
private def sEx2 (φ : SOLForm) : SOLForm := sNot (.all2 (sNot φ))

private lemma sat_sNot (H : HenkinFrame) (ρ0 : Nat → H.Dom) (ρ1 : Nat → (H.Dom → Prop))
    (ρ2 : Nat → (H.Dom → H.Dom → Prop)) (φ : SOLForm) :
    SOLSat H ρ0 ρ1 ρ2 (sNot φ) ↔ ¬ SOLSat H ρ0 ρ1 ρ2 φ := Iff.rfl

private lemma sat_sAnd (H : HenkinFrame) (ρ0 : Nat → H.Dom) (ρ1 : Nat → (H.Dom → Prop))
    (ρ2 : Nat → (H.Dom → H.Dom → Prop)) (φ ψ : SOLForm) :
    SOLSat H ρ0 ρ1 ρ2 (sAnd φ ψ) ↔ SOLSat H ρ0 ρ1 ρ2 φ ∧ SOLSat H ρ0 ρ1 ρ2 ψ := by
  simp only [sAnd, sNot, SOLSat]
  exact ⟨fun h => ⟨Classical.byContradiction fun h1 => h fun h1' _ => h1 h1',
                   Classical.byContradiction fun h2 => h fun _ h2' => h2 h2'⟩,
         fun ⟨h1, h2⟩ h => h h1 h2⟩

private lemma sat_sOr (H : HenkinFrame) (ρ0 : Nat → H.Dom) (ρ1 : Nat → (H.Dom → Prop))
    (ρ2 : Nat → (H.Dom → H.Dom → Prop)) (φ ψ : SOLForm) :
    SOLSat H ρ0 ρ1 ρ2 (sOr φ ψ) ↔ SOLSat H ρ0 ρ1 ρ2 φ ∨ SOLSat H ρ0 ρ1 ρ2 ψ := by
  simp only [sOr, sNot, SOLSat]
  exact ⟨fun h => Classical.byCases Or.inl fun h1 => Or.inr (h h1),
         fun h hn => h.elim (fun h1 => False.elim (hn h1)) id⟩

private lemma sat_sIff (H : HenkinFrame) (ρ0 : Nat → H.Dom) (ρ1 : Nat → (H.Dom → Prop))
    (ρ2 : Nat → (H.Dom → H.Dom → Prop)) (φ ψ : SOLForm) :
    SOLSat H ρ0 ρ1 ρ2 (sIff φ ψ) ↔ (SOLSat H ρ0 ρ1 ρ2 φ ↔ SOLSat H ρ0 ρ1 ρ2 ψ) := by
  rw [sIff, sat_sAnd]; simp only [SOLSat]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private lemma sat_sEx0 (H : HenkinFrame) (ρ0 : Nat → H.Dom) (ρ1 : Nat → (H.Dom → Prop))
    (ρ2 : Nat → (H.Dom → H.Dom → Prop)) (φ : SOLForm) :
    SOLSat H ρ0 ρ1 ρ2 (sEx0 φ) ↔ ∃ x : H.Dom, SOLSat H (extendEnv ρ0 x) ρ1 ρ2 φ := by
  simp only [sEx0, sNot, SOLSat]
  exact ⟨fun h => Classical.byContradiction fun hne => h fun x hx => hne ⟨x, hx⟩,
         fun ⟨x, hx⟩ h => h x hx⟩

private lemma sat_sEx2 (H : HenkinFrame) (ρ0 : Nat → H.Dom) (ρ1 : Nat → (H.Dom → Prop))
    (ρ2 : Nat → (H.Dom → H.Dom → Prop)) (φ : SOLForm) :
    SOLSat H ρ0 ρ1 ρ2 (sEx2 φ) ↔
      ∃ R : H.Dom → H.Dom → Prop, H.Cls2 R ∧ SOLSat H ρ0 ρ1 (extendEnv ρ2 R) φ := by
  simp only [sEx2, sNot, SOLSat]
  exact ⟨fun h => Classical.byContradiction fun hne => h fun R hR hx => hne ⟨R, hR, hx⟩,
         fun ⟨R, hR, hx⟩ h => h R hR hx⟩

private lemma cls1_of_equiv {H : HenkinFrame} {X Y : H.Dom → Prop}
    (hX : H.Cls1 X) (heq : ∀ x, X x ↔ Y x) : H.Cls1 Y := by
  have : X = Y := funext fun x => propext (heq x)
  rwa [← this]

private lemma cls2_of_equiv {H : HenkinFrame} {R S : H.Dom → H.Dom → Prop}
    (hR : H.Cls2 R) (heq : ∀ x y, R x y ↔ S x y) : H.Cls2 S := by
  have : R = S := funext fun x => funext fun y => propext (heq x y)
  rwa [← this]

private def mkEnv0 {H : HenkinFrame} (a b c : H.Dom) : Nat → H.Dom
  | 0 => a
  | 1 => b
  | _ => c

private def mkEnv1 {H : HenkinFrame} (A B : H.Dom → Prop) : Nat → (H.Dom → Prop)
  | 0 => A
  | 1 => B
  | _ => A

private def mkEnv2 {H : HenkinFrame} (E1 E2 E3 E4 : H.Dom → H.Dom → Prop) :
    Nat → (H.Dom → H.Dom → Prop)
  | 0 => E1
  | 1 => E2
  | 2 => E3
  | _ => E4

private lemma mkEnv1_cls {H : HenkinFrame} {A B : H.Dom → Prop}
    (hA : H.Cls1 A) (hB : H.Cls1 B) : ∀ i, H.Cls1 (mkEnv1 A B i)
  | 0 => hA
  | 1 => hB
  | _ + 2 => hA

private lemma mkEnv2_cls {H : HenkinFrame} {E1 E2 E3 E4 : H.Dom → H.Dom → Prop}
    (h1 : H.Cls2 E1) (h2 : H.Cls2 E2) (h3 : H.Cls2 E3) (h4 : H.Cls2 E4) :
    ∀ i, H.Cls2 (mkEnv2 E1 E2 E3 E4 i)
  | 0 => h1
  | 1 => h2
  | 2 => h3
  | _ + 3 => h4

private lemma cls2_insert {H : HenkinFrame} (hCA : SatisfiesCA H)
    {R : H.Dom → H.Dom → Prop} (hR : H.Cls2 R) (V : H.Dom → Prop) (hV : H.Cls1 V)
    (a b : H.Dom) :
    H.Cls2 (fun x y => R x y ∨ (x = a ∧ y = b)) := by
  let φ : SOLForm := sOr (.app2 0 1 0) (sAnd (.eq 1 2) (.eq 0 3))
  have h := hCA.2 φ (mkEnv0 a b a) (mkEnv1 V V) (mkEnv2 R R R R)
    (mkEnv1_cls hV hV) (mkEnv2_cls hR hR hR hR)
  exact cls2_of_equiv h fun x y => by
    simp only [φ, sat_sOr, sat_sAnd, SOLSat, extendEnv, mkEnv0, mkEnv2]

-- ============================================================================
-- Section 2: Basic ZF²_base theory (ordinals, cumulative hierarchy V_α)
-- ============================================================================

private lemma zf_ext {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hZF : SatisfiesZF2Base H V E) {x y : H.Dom} (hx : V x) (hy : V y)
    (heq : ∀ z, E z x ↔ E z y) : x = y :=
  hZF.2.2.2.1 x y hx hy (fun z _ => heq z)

private lemma zf_irrefl {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hCA : SatisfiesCA H) (hZF : SatisfiesZF2Base H V E) {x : H.Dom} (hx : V x) : ¬ E x x := by
  intro hxx
  have hX : H.Cls1 (fun z => z = x) := by
    have h := hCA.1 (.eq 0 1) (mkEnv0 x x x) (mkEnv1 V V) (mkEnv2 E E E E)
      (mkEnv1_cls hZF.1 hZF.1) (mkEnv2_cls hZF.2.1 hZF.2.1 hZF.2.1 hZF.2.1)
    exact cls1_of_equiv h fun z => by simp [SOLSat, extendEnv, mkEnv0]
  obtain ⟨m, _, hm, hmin⟩ := hZF.2.2.2.2.2.2.2.2.2.2 (fun z => z = x) hX ⟨x, hx, rfl⟩
  subst hm
  exact hmin m hxx rfl

private lemma zf_asym {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hCA : SatisfiesCA H) (hZF : SatisfiesZF2Base H V E) {x y : H.Dom}
    (hxy : E x y) (hyx : E y x) : False := by
  have hx := (hZF.2.2.1 x y hxy).1
  have hX : H.Cls1 (fun z => z = x ∨ z = y) := by
    have h := hCA.1 (sOr (.eq 0 1) (.eq 0 2)) (mkEnv0 x y x) (mkEnv1 V V) (mkEnv2 E E E E)
      (mkEnv1_cls hZF.1 hZF.1) (mkEnv2_cls hZF.2.1 hZF.2.1 hZF.2.1 hZF.2.1)
    exact cls1_of_equiv h fun z => by simp [sat_sOr, SOLSat, extendEnv, mkEnv0]
  obtain ⟨m, _, hm, hmin⟩ := hZF.2.2.2.2.2.2.2.2.2.2 (fun z => z = x ∨ z = y) hX ⟨x, hx, Or.inl rfl⟩
  rcases hm with rfl | rfl
  · exact hmin y hyx (Or.inr rfl)
  · exact hmin x hxy (Or.inl rfl)

private lemma zf_no_3cycle {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hCA : SatisfiesCA H) (hZF : SatisfiesZF2Base H V E) {a b c : H.Dom}
    (hab : E a b) (hbc : E b c) (hca : E c a) : False := by
  have ha := (hZF.2.2.1 a b hab).1
  have hX : H.Cls1 (fun z => z = a ∨ z = b ∨ z = c) := by
    have h := hCA.1 (sOr (.eq 0 1) (sOr (.eq 0 2) (.eq 0 3))) (mkEnv0 a b c) (mkEnv1 V V) (mkEnv2 E E E E)
      (mkEnv1_cls hZF.1 hZF.1) (mkEnv2_cls hZF.2.1 hZF.2.1 hZF.2.1 hZF.2.1)
    exact cls1_of_equiv h fun z => by simp [sat_sOr, SOLSat, extendEnv, mkEnv0]
  obtain ⟨m, _, hm, hmin⟩ := hZF.2.2.2.2.2.2.2.2.2.2 _ hX ⟨a, ha, Or.inl rfl⟩
  rcases hm with rfl | rfl | rfl
  · exact hmin c hca (Or.inr (Or.inr rfl))
  · exact hmin a hab (Or.inl rfl)
  · exact hmin b hbc (Or.inr (Or.inl rfl))

private lemma ord_mem_isOrd {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hCA : SatisfiesCA H) (hZF : SatisfiesZF2Base H V E) {α β : H.Dom}
    (hα : IsOrd V E α) (hβα : E β α) : IsOrd V E β := by
  refine ⟨(hZF.2.2.1 β α hβα).1, ?_, ?_⟩
  · intro x hxβ y hyx
    have hxα : E x α := hα.2.1 β hβα x hxβ
    have hyα : E y α := hα.2.1 x hxα y hyx
    rcases hα.2.2 y β hyα hβα with h | rfl | h
    · exact h
    · exact False.elim (zf_asym hCA hZF hxβ hyx)
    · exact False.elim (zf_no_3cycle hCA hZF hxβ h hyx)
  · intro x y hxβ hyβ
    exact hα.2.2 x y (hα.2.1 β hβα x hxβ) (hα.2.1 β hβα y hyβ)

private lemma ord_succ_exists {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hZF : SatisfiesZF2Base H V E) {α : H.Dom} (hα : IsOrd V E α) :
    ∃ s : H.Dom, IsOrd V E s ∧ ∀ z, E z s ↔ E z α ∨ z = α := by
  obtain ⟨p1, hp1V, hp1⟩ := hZF.2.2.2.2.2.1 α α hα.1 hα.1
  obtain ⟨p2, hp2V, hp2⟩ := hZF.2.2.2.2.2.1 α p1 hα.1 hp1V
  obtain ⟨s, hsV, hs⟩ := hZF.2.2.2.2.2.2.1 p2 hp2V
  have hmem : ∀ z, E z s ↔ E z α ∨ z = α := by
    intro z; rw [hs]
    constructor
    · rintro ⟨y, hy, hzy⟩
      rw [hp2] at hy
      rcases hy with rfl | rfl
      · exact Or.inl hzy
      · rw [hp1] at hzy; rcases hzy with rfl | rfl <;> exact Or.inr rfl
    · rintro (hzα | rfl)
      · exact ⟨α, (hp2 α).mpr (Or.inl rfl), hzα⟩
      · exact ⟨p1, (hp2 p1).mpr (Or.inr rfl), (hp1 z).mpr (Or.inl rfl)⟩
  refine ⟨s, ⟨hsV, ?_, ?_⟩, hmem⟩
  · intro x hx y hyx
    rw [hmem] at hx ⊢
    rcases hx with hxα | rfl
    · exact Or.inl (hα.2.1 x hxα y hyx)
    · exact Or.inl hyx
  · intro x y hx hy
    rw [hmem] at hx hy
    rcases hx with hxα | rfl <;> rcases hy with hyα | rfl
    · exact hα.2.2 x y hxα hyα
    · exact Or.inl hxα
    · exact Or.inr (Or.inr hyα)
    · exact Or.inr (Or.inl rfl)

private lemma ord_cls1 {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hCA : SatisfiesCA H) (hZF : SatisfiesZF2Base H V E) : H.Cls1 (IsOrd V E) := by
  let φ_trans : SOLForm := .all0 (.imp (.app2 0 0 1) (.all0 (.imp (.app2 0 0 1) (.app2 0 0 2))))
  let φ_lin : SOLForm := .all0 (.all0 (.imp (.app2 0 1 2) (.imp (.app2 0 0 2)
    (sOr (.app2 0 1 0) (sOr (.eq 1 0) (.app2 0 0 1))))))
  let φ : SOLForm := sAnd (.app1 0 0) (sAnd φ_trans φ_lin)
  obtain ⟨e, _, _⟩ := hZF.2.2.2.2.1
  have h := hCA.1 φ (mkEnv0 e e e) (mkEnv1 V V) (mkEnv2 E E E E)
    (mkEnv1_cls hZF.1 hZF.1) (mkEnv2_cls hZF.2.1 hZF.2.1 hZF.2.1 hZF.2.1)
  exact cls1_of_equiv h fun α => by
    simp only [φ, φ_trans, φ_lin, sat_sAnd, sat_sOr, SOLSat, extendEnv, mkEnv1, mkEnv2, IsOrd]

-- Trichotomy of any two ordinals in ZF²_base
private lemma ord_trichotomy {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hCA : SatisfiesCA H) (hZF : SatisfiesZF2Base H V E) {α β : H.Dom}
    (hα : IsOrd V E α) (hβ : IsOrd V E β) : E α β ∨ α = β ∨ E β α := by
  apply Classical.byContradiction
  intro hnot
  -- Consider X x := IsOrd V E x ∧ ∃ y, IsOrd V E y ∧ ¬(E x y ∨ x = y ∨ E y x)
  have hOrd : H.Cls1 (IsOrd V E) := ord_cls1 hCA hZF
  let X : H.Dom → Prop := fun x =>
    IsOrd V E x ∧ ∃ y, IsOrd V E y ∧ ¬(E x y ∨ x = y ∨ E y x)
  have hX : H.Cls1 X := by
    let φ : SOLForm := sAnd (.app1 1 0) (sEx0 (sAnd (.app1 1 0)
      (sNot (sOr (.app2 0 1 0) (sOr (.eq 1 0) (.app2 0 0 1))))))
    obtain ⟨e, _, _⟩ := hZF.2.2.2.2.1
    have h := hCA.1 φ (mkEnv0 e e e) (mkEnv1 V (IsOrd V E)) (mkEnv2 E E E E)
      (mkEnv1_cls hZF.1 hOrd) (mkEnv2_cls hZF.2.1 hZF.2.1 hZF.2.1 hZF.2.1)
    exact cls1_of_equiv h fun x => by
      simp only [φ, sat_sAnd, sat_sEx0, sat_sNot, sat_sOr, SOLSat, extendEnv, mkEnv1, mkEnv2, X]
  obtain ⟨m, hmV, ⟨hmOrd, ⟨y0, hy0Ord, hny0⟩⟩, hmMin⟩ :=
    hZF.2.2.2.2.2.2.2.2.2.2 X hX ⟨α, hα.1, hα, β, hβ, hnot⟩
  -- Now minimize y for this fixed m
  let Y : H.Dom → Prop := fun y => IsOrd V E y ∧ ¬(E m y ∨ m = y ∨ E y m)
  have hY : H.Cls1 Y := by
    let φ : SOLForm := sAnd (.app1 1 0)
      (sNot (sOr (.app2 0 1 0) (sOr (.eq 1 0) (.app2 0 0 1))))
    have h := hCA.1 φ (mkEnv0 m m m) (mkEnv1 V (IsOrd V E)) (mkEnv2 E E E E)
      (mkEnv1_cls hZF.1 hOrd) (mkEnv2_cls hZF.2.1 hZF.2.1 hZF.2.1 hZF.2.1)
    exact cls1_of_equiv h fun y => by
      simp only [φ, sat_sAnd, sat_sNot, sat_sOr, SOLSat, extendEnv, mkEnv0, mkEnv1, mkEnv2, Y]
  obtain ⟨n, hnV, ⟨hnOrd, hmn⟩, hnMin⟩ :=
    hZF.2.2.2.2.2.2.2.2.2.2 Y hY ⟨y0, hy0Ord.1, hy0Ord, hny0⟩
  -- Show m = n by Extensionality, contradicting hmn!
  have heq : m = n := by
    apply zf_ext hZF hmV hnV
    intro z
    constructor
    · intro hzm
      have hzOrd : IsOrd V E z := ord_mem_isOrd hCA hZF hmOrd hzm
      have htri : E z n ∨ z = n ∨ E n z :=
        Classical.byContradiction fun hnz => hmMin z hzm ⟨hzOrd, n, hnOrd, hnz⟩
      rcases htri with h | rfl | h
      · exact h
      · exact False.elim (hmn (Or.inr (Or.inr hzm)))
      · exact False.elim (hmn (Or.inr (Or.inr (hmOrd.2.1 z hzm n h))))
    · intro hzn
      have hzOrd : IsOrd V E z := ord_mem_isOrd hCA hZF hnOrd hzn
      have htri : E m z ∨ m = z ∨ E z m :=
        Classical.byContradiction fun hmz => hnMin z hzn ⟨hzOrd, hmz⟩
      rcases htri with h | rfl | h
      · exact False.elim (hmn (Or.inl (hnOrd.2.1 z hzn m h)))
      · exact False.elim (hmn (Or.inl hzn))
      · exact h
  exact hmn (Or.inr (Or.inl heq))

-- Union of a set of ordinals is an ordinal
private lemma ord_union_isOrd {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hCA : SatisfiesCA H) (hZF : SatisfiesZF2Base H V E) {c u : H.Dom}
    (huV : V u) (hc : ∀ x, E x c → IsOrd V E x)
    (hu : ∀ z, E z u ↔ ∃ y, E y c ∧ E z y) : IsOrd V E u := by
  refine ⟨huV, ?_, ?_⟩
  · intro x hxu z hzx
    obtain ⟨y, hyc, hxy⟩ := (hu x).mp hxu
    exact (hu z).mpr ⟨y, hyc, (hc y hyc).2.1 x hxy z hzx⟩
  · intro x y hxu hyu
    obtain ⟨a, hac, hxa⟩ := (hu x).mp hxu
    obtain ⟨b, hbc, hyb⟩ := (hu y).mp hyu
    exact ord_trichotomy hCA hZF (ord_mem_isOrd hCA hZF (hc a hac) hxa)
      (ord_mem_isOrd hCA hZF (hc b hbc) hyb)

-- Cumulative rank hierarchy relation `VRel V E α a`
private def IsRankHier {H : HenkinFrame} (V : H.Dom → Prop) (E : H.Dom → H.Dom → Prop)
    (F : H.Dom → H.Dom → Prop) : Prop :=
  ∀ α a, F α a →
    IsOrd V E α ∧ V a ∧
    (∀ β, E β α → ∃ b, F β b) ∧
    (∀ z, V z → (E z a ↔ ∃ β, E β α ∧ ∃ b, F β b ∧ ∀ u, E u z → E u b))

private def VRel {H : HenkinFrame} (V : H.Dom → Prop) (E : H.Dom → H.Dom → Prop)
    (α a : H.Dom) : Prop :=
  ∃ F : H.Dom → H.Dom → Prop, H.Cls2 F ∧ IsRankHier V E F ∧ F α a

private lemma vrel_cls2 {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hCA : SatisfiesCA H) (hZF : SatisfiesZF2Base H V E) : H.Cls2 (VRel V E) := by
  have hOrd : H.Cls1 (IsOrd V E) := ord_cls1 hCA hZF
  let φ_down : SOLForm := .all0 (.imp (.app2 1 0 2) (sEx0 (.app2 0 1 0)))
  let φ_mem : SOLForm :=
    .all0 (.imp (.app1 0 0)
      (sIff (.app2 1 0 1)
        (sEx0 (sAnd (.app2 1 0 3)
          (sEx0 (sAnd (.app2 0 1 0)
            (.all0 (.imp (.app2 1 0 3) (.app2 1 0 1)))))))))
  let φ_hier : SOLForm :=
    .all0 (.all0 (.imp (.app2 0 1 0)
      (sAnd (.app1 1 1) (sAnd (.app1 0 0) (sAnd φ_down φ_mem)))))
  let φ : SOLForm := sEx2 (sAnd φ_hier (.app2 0 1 0))
  obtain ⟨e, _, _⟩ := hZF.2.2.2.2.1
  have h := hCA.2 φ (mkEnv0 e e e) (mkEnv1 V (IsOrd V E)) (mkEnv2 E E E E)
    (mkEnv1_cls hZF.1 hOrd) (mkEnv2_cls hZF.2.1 hZF.2.1 hZF.2.1 hZF.2.1)
  exact cls2_of_equiv h fun α a => by
    simp only [φ, φ_hier, φ_down, φ_mem, sat_sEx2, sat_sAnd, sat_sIff, sat_sEx0, SOLSat,
      extendEnv, mkEnv1, mkEnv2, VRel, IsRankHier]

private lemma vrel_func {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hCA : SatisfiesCA H) (hZF : SatisfiesZF2Base H V E) :
    ∀ α a₁ a₂, VRel V E α a₁ → VRel V E α a₂ → a₁ = a₂ := by
  apply Classical.byContradiction
  intro hnot
  have hVR : H.Cls2 (VRel V E) := vrel_cls2 hCA hZF
  let X : H.Dom → Prop := fun α => ∃ a₁ a₂, VRel V E α a₁ ∧ VRel V E α a₂ ∧ a₁ ≠ a₂
  have hX : H.Cls1 X := by
    let φ : SOLForm := sEx0 (sEx0 (sAnd (.app2 0 2 1) (sAnd (.app2 0 2 0) (sNot (.eq 1 0)))))
    obtain ⟨e, _, _⟩ := hZF.2.2.2.2.1
    have h := hCA.1 φ (mkEnv0 e e e) (mkEnv1 V V) (mkEnv2 (VRel V E) E E E)
      (mkEnv1_cls hZF.1 hZF.1) (mkEnv2_cls hVR hZF.2.1 hZF.2.1 hZF.2.1)
    exact cls1_of_equiv h fun α => by
      simp only [φ, sat_sEx0, sat_sAnd, sat_sNot, SOLSat, extendEnv, mkEnv2, X]
  have hex : ∃ α, V α ∧ X α := by
    have : ∃ α a₁ a₂, VRel V E α a₁ ∧ VRel V E α a₂ ∧ a₁ ≠ a₂ :=
      Classical.byContradiction fun h => hnot fun α a₁ a₂ h1 h2 =>
        Classical.byContradiction fun hne => h ⟨α, a₁, a₂, h1, h2, hne⟩
    obtain ⟨α, a₁, a₂, h1, h2, hne⟩ := this
    obtain ⟨F, hFc, hF, hF1⟩ := h1
    exact ⟨α, (hF α a₁ hF1).1.1, a₁, a₂, ⟨F, hFc, hF, hF1⟩, h2, hne⟩
  obtain ⟨m, _, ⟨a₁, a₂, ⟨F₁, hF₁c, hF₁, h1⟩, ⟨F₂, hF₂c, hF₂, h2⟩, hne⟩, hmin⟩ :=
    hZF.2.2.2.2.2.2.2.2.2.2 X hX hex
  apply hne
  apply zf_ext hZF (hF₁ m a₁ h1).2.1 (hF₂ m a₂ h2).2.1
  intro z
  constructor
  · intro hza₁
    have hzV := (hZF.2.2.1 z a₁ hza₁).1
    obtain ⟨β, hβm, b₁, hF₁β, hsub⟩ := ((hF₁ m a₁ h1).2.2.2 z hzV).mp hza₁
    obtain ⟨b₂, hF₂β⟩ := (hF₂ m a₂ h2).2.2.1 β hβm
    have hb_eq : b₁ = b₂ := Classical.byContradiction fun hne' =>
      hmin β hβm ⟨b₁, b₂, ⟨F₁, hF₁c, hF₁, hF₁β⟩, ⟨F₂, hF₂c, hF₂, hF₂β⟩, hne'⟩
    rw [hb_eq] at hsub
    exact ((hF₂ m a₂ h2).2.2.2 z hzV).mpr ⟨β, hβm, b₂, hF₂β, hsub⟩
  · intro hza₂
    have hzV := (hZF.2.2.1 z a₂ hza₂).1
    obtain ⟨β, hβm, b₂, hF₂β, hsub⟩ := ((hF₂ m a₂ h2).2.2.2 z hzV).mp hza₂
    obtain ⟨b₁, hF₁β⟩ := (hF₁ m a₁ h1).2.2.1 β hβm
    have hb_eq : b₁ = b₂ := Classical.byContradiction fun hne' =>
      hmin β hβm ⟨b₁, b₂, ⟨F₁, hF₁c, hF₁, hF₁β⟩, ⟨F₂, hF₂c, hF₂, hF₂β⟩, hne'⟩
    rw [← hb_eq] at hsub
    exact ((hF₁ m a₁ h1).2.2.2 z hzV).mpr ⟨β, hβm, b₁, hF₁β, hsub⟩

private lemma vrel_isRankHier {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hCA : SatisfiesCA H) (hZF : SatisfiesZF2Base H V E) : IsRankHier V E (VRel V E) := by
  intro α a ⟨F, hFc, hF, hFαa⟩
  obtain ⟨hOrd, hVa, hdown, hiff⟩ := hF α a hFαa
  refine ⟨hOrd, hVa, fun β hβα => ?_, fun z hz => ?_⟩
  · obtain ⟨b, hFb⟩ := hdown β hβα
    exact ⟨b, F, hFc, hF, hFb⟩
  · constructor
    · intro hza
      obtain ⟨β, hβα, b, hFb, hsub⟩ := (hiff z hz).mp hza
      exact ⟨β, hβα, b, ⟨F, hFc, hF, hFb⟩, hsub⟩
    · rintro ⟨β, hβα, b, hVRb, hsub⟩
      obtain ⟨b', hFb'⟩ := hdown β hβα
      have heq : b = b' := vrel_func hCA hZF β b b' hVRb ⟨F, hFc, hF, hFb'⟩
      rw [heq] at hsub
      exact (hiff z hz).mpr ⟨β, hβα, b', hFb', hsub⟩

private lemma vrel_total {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hCA : SatisfiesCA H) (hZF : SatisfiesZF2Base H V E) :
    ∀ α, IsOrd V E α → ∃ a, VRel V E α a := by
  apply Classical.byContradiction
  intro hnot
  have hOrd : H.Cls1 (IsOrd V E) := ord_cls1 hCA hZF
  have hVR : H.Cls2 (VRel V E) := vrel_cls2 hCA hZF
  let X : H.Dom → Prop := fun α => IsOrd V E α ∧ ¬ ∃ a, VRel V E α a
  have hX : H.Cls1 X := by
    let φ : SOLForm := sAnd (.app1 1 0) (sNot (sEx0 (.app2 0 1 0)))
    obtain ⟨e, _, _⟩ := hZF.2.2.2.2.1
    have h := hCA.1 φ (mkEnv0 e e e) (mkEnv1 V (IsOrd V E)) (mkEnv2 (VRel V E) E E E)
      (mkEnv1_cls hZF.1 hOrd) (mkEnv2_cls hVR hZF.2.1 hZF.2.1 hZF.2.1)
    exact cls1_of_equiv h fun α => by
      simp only [φ, sat_sAnd, sat_sNot, sat_sEx0, SOLSat, extendEnv, mkEnv1, mkEnv2, X]
  have hex : ∃ α, V α ∧ X α := by
    have : ∃ α, IsOrd V E α ∧ ¬ ∃ a, VRel V E α a :=
      Classical.byContradiction fun h => hnot fun α hα =>
        Classical.byContradiction fun hna => h ⟨α, hα, hna⟩
    obtain ⟨α, hα, hna⟩ := this
    exact ⟨α, hα.1, hα, hna⟩
  obtain ⟨α, hαV, ⟨hαOrd, hαNone⟩, hαMin⟩ := hZF.2.2.2.2.2.2.2.2.2.2 X hX hex
  -- For every β ∈ α, there is a unique b with VRel V E β b, hence a unique p = P(b)
  let P_rel : H.Dom → H.Dom → Prop := fun β p =>
    V p ∧ ∃ b, VRel V E β b ∧ ∀ z, V z → (E z p ↔ ∀ u, E u z → E u b)
  have hP_cls2 : H.Cls2 P_rel := by
    let φ : SOLForm := sAnd (.app1 0 0)
      (sEx0 (sAnd (.app2 0 2 0)
        (.all0 (.imp (.app1 0 0)
          (sIff (.app2 1 0 2) (.all0 (.imp (.app2 1 0 1) (.app2 1 0 2))))))))
    obtain ⟨e, _, _⟩ := hZF.2.2.2.2.1
    have h := hCA.2 φ (mkEnv0 e e e) (mkEnv1 V V) (mkEnv2 (VRel V E) E E E)
      (mkEnv1_cls hZF.1 hZF.1) (mkEnv2_cls hVR hZF.2.1 hZF.2.1 hZF.2.1)
    exact cls2_of_equiv h fun β p => by
      simp only [φ, sat_sAnd, sat_sEx0, sat_sIff, SOLSat, extendEnv, mkEnv1, mkEnv2, P_rel]
  have hP_func : ∀ β, E β α → ∃ p, V p ∧ P_rel β p ∧ ∀ p', V p' → P_rel β p' → p' = p := by
    intro β hβα
    have hβOrd : IsOrd V E β := ord_mem_isOrd hCA hZF hαOrd hβα
    have hex_b : ∃ b, VRel V E β b :=
      Classical.byContradiction fun hnb => hαMin β hβα ⟨hβOrd, hnb⟩
    obtain ⟨b, hVRb⟩ := hex_b
    have hbV : V b := (vrel_isRankHier hCA hZF β b hVRb).2.1
    obtain ⟨p, hpV, hp⟩ := hZF.2.2.2.2.2.2.2.1 b hbV
    refine ⟨p, hpV, ⟨hpV, b, hVRb, hp⟩, fun p' hp'V ⟨_, b', hVRb', hp'⟩ => ?_⟩
    have hbb' : b' = b := vrel_func hCA hZF β b' b hVRb' hVRb
    rw [hbb'] at hp'
    apply zf_ext hZF hp'V hpV
    intro z
    constructor
    · intro hzp'; exact (hp z (hZF.2.2.1 z p' hzp').1).mpr ((hp' z (hZF.2.2.1 z p' hzp').1).mp hzp')
    · intro hzp; exact (hp' z (hZF.2.2.1 z p hzp).1).mpr ((hp z (hZF.2.2.1 z p hzp).1).mp hzp)
  obtain ⟨c, hcV, hc⟩ := hZF.2.2.2.2.2.2.2.2.2.1 P_rel hP_cls2 α hαV hP_func
  obtain ⟨a, haV, ha⟩ := hZF.2.2.2.2.2.2.1 c hcV
  -- Extend VRel by (α, a)
  let F : H.Dom → H.Dom → Prop := fun γ x => VRel V E γ x ∨ (γ = α ∧ x = a)
  have hF_cls2 : H.Cls2 F := cls2_insert hCA hVR V hZF.1 α a
  have hF_hier : IsRankHier V E F := by
    intro γ x hγx
    rcases hγx with hVRγx | ⟨rfl, rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := vrel_isRankHier hCA hZF γ x hVRγx
      refine ⟨h1, h2, fun β hβγ => ?_, fun z hz => ?_⟩
      · obtain ⟨b, hVRb⟩ := h3 β hβγ; exact ⟨b, Or.inl hVRb⟩
      · rw [h4 z hz]
        constructor
        · rintro ⟨β, hβγ, b, hVRb, hsub⟩; exact ⟨β, hβγ, b, Or.inl hVRb, hsub⟩
        · rintro ⟨β, hβγ, b, hFb, hsub⟩
          rcases hFb with hVRb | ⟨hβα_eq, _⟩
          · exact ⟨β, hβγ, b, hVRb, hsub⟩
          · rw [hβα_eq] at hβγ
            obtain ⟨b', hVRb'⟩ := h3 α hβγ
            exact False.elim (hαNone ⟨b', hVRb'⟩)
    · refine ⟨hαOrd, haV, fun β hβα => ?_, fun z hz => ?_⟩
      · have hβOrd : IsOrd V E β := ord_mem_isOrd hCA hZF hαOrd hβα
        obtain ⟨b, hVRb⟩ := Classical.byContradiction fun hnb => hαMin β hβα ⟨hβOrd, hnb⟩
        exact ⟨b, Or.inl hVRb⟩
      · rw [ha]
        constructor
        · rintro ⟨p, hpc, hzp⟩
          obtain ⟨β, hβα, _, b, hVRb, hp⟩ := (hc p).mp hpc
          exact ⟨β, hβα, b, Or.inl hVRb, (hp z hz).mp hzp⟩
        · rintro ⟨β, hβα, b, hFb, hsub⟩
          rcases hFb with hVRb | ⟨rfl, rfl⟩
          · obtain ⟨p, _, hPβp, _⟩ := hP_func β hβα
            have ⟨_, b', hVRb', hp'⟩ := hPβp
            have hbb' : b = b' := vrel_func hCA hZF β b b' hVRb hVRb'
            rw [hbb'] at hsub
            exact ⟨p, (hc p).mpr ⟨β, hβα, hPβp⟩, (hp' z hz).mpr hsub⟩
          · exact False.elim (zf_irrefl hCA hZF hαV hβα)
  exact hαNone ⟨a, F, hF_cls2, hF_hier, Or.inr ⟨rfl, rfl⟩⟩

private lemma vrel_mono {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hCA : SatisfiesCA H) (hZF : SatisfiesZF2Base H V E) {α β a b : H.Dom}
    (hα : VRel V E α a) (hβ : VRel V E β b) (hαβ : E α β) :
    ∀ z, E z a → E z b := by
  intro z hza
  have hzV := (hZF.2.2.1 z a hza).1
  have hα_hier := vrel_isRankHier hCA hZF α a hα
  have hβ_hier := vrel_isRankHier hCA hZF β b hβ
  obtain ⟨γ, hγα, c, hVRc, hsub⟩ := (hα_hier.2.2.2 z hzV).mp hza
  exact (hβ_hier.2.2.2 z hzV).mpr ⟨γ, hβ_hier.1.2.1 α hαβ γ hγα, c, hVRc, hsub⟩

private lemma every_set_in_vrel {H : HenkinFrame} {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    (hCA : SatisfiesCA H) (hZF : SatisfiesZF2Base H V E) :
    ∀ x, V x → ∃ α a, VRel V E α a ∧ E x a := by
  apply Classical.byContradiction
  intro hnot
  have hVR : H.Cls2 (VRel V E) := vrel_cls2 hCA hZF
  let X : H.Dom → Prop := fun x => ¬ ∃ α a, VRel V E α a ∧ E x a
  have hX : H.Cls1 X := by
    let φ : SOLForm := sNot (sEx0 (sEx0 (sAnd (.app2 0 1 0) (.app2 1 2 0))))
    obtain ⟨e, _, _⟩ := hZF.2.2.2.2.1
    have h := hCA.1 φ (mkEnv0 e e e) (mkEnv1 V V) (mkEnv2 (VRel V E) E E E)
      (mkEnv1_cls hZF.1 hZF.1) (mkEnv2_cls hVR hZF.2.1 hZF.2.1 hZF.2.1)
    exact cls1_of_equiv h fun x => by
      simp only [φ, sat_sNot, sat_sEx0, sat_sAnd, SOLSat, extendEnv, mkEnv2, X]
  have hex : ∃ x, V x ∧ X x :=
    Classical.byContradiction fun h => hnot fun x hx =>
      Classical.byContradiction fun hnx => h ⟨x, hx, hnx⟩
  obtain ⟨m, hmV, hmX, hmMin⟩ := hZF.2.2.2.2.2.2.2.2.2.2 X hX hex
  -- For each u ∈ m, let R_rank u α := VRel V E α a ∧ E u a and α is E-minimal such
  let R_rank : H.Dom → H.Dom → Prop := fun u α =>
    (∃ a, VRel V E α a ∧ E u a) ∧ ∀ β, E β α → ¬ ∃ b, VRel V E β b ∧ E u b
  have hR_cls2 : H.Cls2 R_rank := by
    let φ : SOLForm := sAnd (sEx0 (sAnd (.app2 0 1 0) (.app2 1 2 0)))
      (.all0 (.imp (.app2 1 0 1) (sNot (sEx0 (sAnd (.app2 0 1 0) (.app2 1 3 0))))))
    obtain ⟨e, _, _⟩ := hZF.2.2.2.2.1
    have h := hCA.2 φ (mkEnv0 e e e) (mkEnv1 V V) (mkEnv2 (VRel V E) E E E)
      (mkEnv1_cls hZF.1 hZF.1) (mkEnv2_cls hVR hZF.2.1 hZF.2.1 hZF.2.1)
    exact cls2_of_equiv h fun u α => by
      simp only [φ, sat_sAnd, sat_sEx0, sat_sNot, SOLSat, extendEnv, mkEnv2, R_rank]
  have hR_func : ∀ u, E u m → ∃ α, V α ∧ R_rank u α ∧ ∀ α', V α' → R_rank u α' → α' = α := by
    intro u hum
    have hex_u : ∃ α a, VRel V E α a ∧ E u a :=
      Classical.byContradiction fun hnu => hmMin u hum hnu
    let Yu : H.Dom → Prop := fun α => ∃ a, VRel V E α a ∧ E u a
    have hYu : H.Cls1 Yu := by
      let φ : SOLForm := sEx0 (sAnd (.app2 0 1 0) (.app2 1 2 0))
      have h := hCA.1 φ (mkEnv0 u u u) (mkEnv1 V V) (mkEnv2 (VRel V E) E E E)
        (mkEnv1_cls hZF.1 hZF.1) (mkEnv2_cls hVR hZF.2.1 hZF.2.1 hZF.2.1)
      exact cls1_of_equiv h fun α => by
        simp only [φ, sat_sEx0, sat_sAnd, SOLSat, extendEnv, mkEnv0, mkEnv2, Yu]
    obtain ⟨α0, a0, hVR0, hu0⟩ := hex_u
    obtain ⟨α, hαV, hYuα, hαMin⟩ :=
      hZF.2.2.2.2.2.2.2.2.2.2 Yu hYu ⟨α0, (vrel_isRankHier hCA hZF α0 a0 hVR0).1.1, a0, hVR0, hu0⟩
    refine ⟨α, hαV, ⟨hYuα, hαMin⟩, fun α' _ ⟨⟨a', hVR', hu'⟩, hα'Min⟩ => ?_⟩
    have ⟨a, hVRa, _⟩ := hYuα
    rcases ord_trichotomy hCA hZF (vrel_isRankHier hCA hZF α' a' hVR').1
        (vrel_isRankHier hCA hZF α a hVRa).1 with h | rfl | h
    · exact False.elim (hαMin α' h ⟨a', hVR', hu'⟩)
    · rfl
    · exact False.elim (hα'Min α h hYuα)
  obtain ⟨c, hcV, hc⟩ := hZF.2.2.2.2.2.2.2.2.2.1 R_rank hR_cls2 m hmV hR_func
  obtain ⟨γ, hγV, hγ⟩ := hZF.2.2.2.2.2.2.1 c hcV
  have hγOrd : IsOrd V E γ := ord_union_isOrd hCA hZF hγV
    (fun α hαc => by
      obtain ⟨u, _, ⟨⟨a, hVRa, _⟩, _⟩⟩ := (hc α).mp hαc
      exact (vrel_isRankHier hCA hZF α a hVRa).1)
    hγ
  obtain ⟨s, hsOrd, hs⟩ := ord_succ_exists hZF hγOrd
  obtain ⟨s2, hs2Ord, hs2⟩ := ord_succ_exists hZF hsOrd
  obtain ⟨Vs, hVRs⟩ := vrel_total hCA hZF s hsOrd
  obtain ⟨Vs2, hVRs2⟩ := vrel_total hCA hZF s2 hs2Ord
  -- Show m ⊆ Vs, hence m ∈ Vs2
  have hm_sub : ∀ u, E u m → E u Vs := by
    intro u hum
    obtain ⟨α, _, hR_uα, _⟩ := hR_func u hum
    have ⟨⟨a, hVRa, hua⟩, _⟩ := hR_uα
    have hαc : E α c := (hc α).mpr ⟨u, hum, hR_uα⟩
    have hα_le_γ : E α γ ∨ α = γ := by
      rcases ord_trichotomy hCA hZF (vrel_isRankHier hCA hZF α a hVRa).1 hγOrd with h | rfl | h
      · exact Or.inl h
      · exact Or.inr rfl
      · exact False.elim (zf_irrefl hCA hZF hγV ((hγ γ).mpr ⟨α, hαc, h⟩))
    have hαs : E α s := (hs α).mpr hα_le_γ
    exact vrel_mono hCA hZF hVRa hVRs hαs u hua
  have hm_in : E m Vs2 :=
    ((vrel_isRankHier hCA hZF s2 Vs2 hVRs2).2.2.2 m hmV).mpr
      ⟨s, (hs2 s).mpr (Or.inr rfl), Vs, hVRs, hm_sub⟩
  exact hmX ⟨s2, Vs2, hVRs2, hm_in⟩

-- ============================================================================
-- Section 3: Väänänen–Wang Internal Categoricity via Bisimulation
-- ============================================================================

private def IsBisim {H : HenkinFrame} (V : H.Dom → Prop) (E : H.Dom → H.Dom → Prop)
    (V' : H.Dom → Prop) (E' : H.Dom → H.Dom → Prop) (S : H.Dom → H.Dom → Prop) : Prop :=
  ∀ x y, S x y →
    V x ∧ V' y ∧
    (∀ u, E u x → ∃ v, E' v y ∧ S u v) ∧
    (∀ v, E' v y → ∃ u, E u x ∧ S u v)

private def MaxBisim {H : HenkinFrame} (V : H.Dom → Prop) (E : H.Dom → H.Dom → Prop)
    (V' : H.Dom → Prop) (E' : H.Dom → H.Dom → Prop) (x y : H.Dom) : Prop :=
  ∃ S : H.Dom → H.Dom → Prop, H.Cls2 S ∧ IsBisim V E V' E' S ∧ S x y

private lemma maxBisim_cls2 {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    {V' : H.Dom → Prop} {E' : H.Dom → H.Dom → Prop}
    (hZF : SatisfiesZF2Base H V E) (hZF' : SatisfiesZF2Base H V' E') :
    H.Cls2 (MaxBisim V E V' E') := by
  -- ρ1: 0 ↦ V, 1 ↦ V'
  -- ρ2 (inside sEx2): 0 ↦ S, 1 ↦ E, 2 ↦ E'
  let φ_bisim : SOLForm :=
    .all0 (.all0 (.imp (.app2 0 1 0)
      (sAnd (.app1 0 1) (sAnd (.app1 1 0)
        (sAnd (.all0 (.imp (.app2 1 0 2) (sEx0 (sAnd (.app2 2 0 2) (.app2 0 1 0)))))
              (.all0 (.imp (.app2 2 0 1) (sEx0 (sAnd (.app2 1 0 3) (.app2 0 0 1))))))))))
  let φ : SOLForm := sEx2 (sAnd φ_bisim (.app2 0 1 0))
  obtain ⟨e, _, _⟩ := hZF.2.2.2.2.1
  have h := hCA.2 φ (mkEnv0 e e e) (mkEnv1 V V') (mkEnv2 E E' E E)
    (mkEnv1_cls hZF.1 hZF'.1) (mkEnv2_cls hZF.2.1 hZF'.2.1 hZF.2.1 hZF.2.1)
  exact cls2_of_equiv h fun x y => by
    simp only [φ, φ_bisim, sat_sEx2, sat_sAnd, sat_sEx0, SOLSat, extendEnv, mkEnv1, mkEnv2,
      MaxBisim, IsBisim]

private lemma maxBisim_isBisim {H : HenkinFrame}
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    {V' : H.Dom → Prop} {E' : H.Dom → H.Dom → Prop} :
    IsBisim V E V' E' (MaxBisim V E V' E') := by
  intro x y ⟨S, hSc, hS, hSxy⟩
  obtain ⟨hx, hy, hforth, hback⟩ := hS x y hSxy
  refine ⟨hx, hy, ?_, ?_⟩
  · intro u hux; obtain ⟨v, hvy, hSuv⟩ := hforth u hux; exact ⟨v, hvy, S, hSc, hS, hSuv⟩
  · intro v hvy; obtain ⟨u, hux, hSuv⟩ := hback v hvy; exact ⟨u, hux, S, hSc, hS, hSuv⟩

private lemma maxBisim_func {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    {V' : H.Dom → Prop} {E' : H.Dom → H.Dom → Prop}
    (hZF : SatisfiesZF2Base H V E) (hZF' : SatisfiesZF2Base H V' E') :
    ∀ x y₁ y₂, MaxBisim V E V' E' x y₁ → MaxBisim V E V' E' x y₂ → y₁ = y₂ := by
  apply Classical.byContradiction
  intro hnot
  have hR : H.Cls2 (MaxBisim V E V' E') := maxBisim_cls2 hCA hZF hZF'
  let X : H.Dom → Prop := fun x =>
    ∃ y₁ y₂, MaxBisim V E V' E' x y₁ ∧ MaxBisim V E V' E' x y₂ ∧ y₁ ≠ y₂
  have hX : H.Cls1 X := by
    let φ : SOLForm := sEx0 (sEx0 (sAnd (.app2 0 2 1) (sAnd (.app2 0 2 0) (sNot (.eq 1 0)))))
    obtain ⟨e, _, _⟩ := hZF.2.2.2.2.1
    have h := hCA.1 φ (mkEnv0 e e e) (mkEnv1 V V') (mkEnv2 (MaxBisim V E V' E') E E' E)
      (mkEnv1_cls hZF.1 hZF'.1) (mkEnv2_cls hR hZF.2.1 hZF'.2.1 hZF.2.1)
    exact cls1_of_equiv h fun x => by
      simp only [φ, sat_sEx0, sat_sAnd, sat_sNot, SOLSat, extendEnv, mkEnv2, X]
  have hex : ∃ x, V x ∧ X x := by
    have : ∃ x y₁ y₂, MaxBisim V E V' E' x y₁ ∧ MaxBisim V E V' E' x y₂ ∧ y₁ ≠ y₂ :=
      Classical.byContradiction fun h => hnot fun x y₁ y₂ h1 h2 =>
        Classical.byContradiction fun hne => h ⟨x, y₁, y₂, h1, h2, hne⟩
    obtain ⟨x, y₁, y₂, h1, h2, hne⟩ := this
    exact ⟨x, (maxBisim_isBisim x y₁ h1).1, y₁, y₂, h1, h2, hne⟩
  obtain ⟨m, _, ⟨y₁, y₂, h1, h2, hne⟩, hmin⟩ := hZF.2.2.2.2.2.2.2.2.2.2 X hX hex
  apply hne
  apply zf_ext hZF' (maxBisim_isBisim m y₁ h1).2.1 (maxBisim_isBisim m y₂ h2).2.1
  intro v
  constructor
  · intro hv1
    obtain ⟨u, hum, huv⟩ := (maxBisim_isBisim m y₁ h1).2.2.2 v hv1
    obtain ⟨v', hv'2, huv'⟩ := (maxBisim_isBisim m y₂ h2).2.2.1 u hum
    have heq : v = v' := Classical.byContradiction fun hne' => hmin u hum ⟨v, v', huv, huv', hne'⟩
    rwa [heq]
  · intro hv2
    obtain ⟨u, hum, huv⟩ := (maxBisim_isBisim m y₂ h2).2.2.2 v hv2
    obtain ⟨v', hv'1, huv'⟩ := (maxBisim_isBisim m y₁ h1).2.2.1 u hum
    have heq : v = v' := Classical.byContradiction fun hne' => hmin u hum ⟨v, v', huv, huv', hne'⟩
    rwa [heq]

private lemma maxBisim_symm {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    {V' : H.Dom → Prop} {E' : H.Dom → H.Dom → Prop}
    (hZF : SatisfiesZF2Base H V E) (hZF' : SatisfiesZF2Base H V' E')
    {x y : H.Dom} (h : MaxBisim V E V' E' x y) : MaxBisim V' E' V E y x := by
  obtain ⟨S, hSc, hS, hSxy⟩ := h
  let S' : H.Dom → H.Dom → Prop := fun a b => S b a
  have hS'c : H.Cls2 S' := by
    obtain ⟨e, _, _⟩ := hZF.2.2.2.2.1
    have h1 := hCA.2 (.app2 0 0 1) (mkEnv0 e e e) (mkEnv1 V V') (mkEnv2 S E E' E)
      (mkEnv1_cls hZF.1 hZF'.1) (mkEnv2_cls hSc hZF.2.1 hZF'.2.1 hZF.2.1)
    exact cls2_of_equiv h1 fun a b => by simp [SOLSat, extendEnv, mkEnv2, S']
  refine ⟨S', hS'c, fun a b hab => ?_, hSxy⟩
  obtain ⟨hb, ha, h1, h2⟩ := hS b a hab
  exact ⟨ha, hb, h2, h1⟩

private lemma maxBisim_inj {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    {V' : H.Dom → Prop} {E' : H.Dom → H.Dom → Prop}
    (hZF : SatisfiesZF2Base H V E) (hZF' : SatisfiesZF2Base H V' E') :
    ∀ x₁ x₂ y, MaxBisim V E V' E' x₁ y → MaxBisim V E V' E' x₂ y → x₁ = x₂ := fun x₁ x₂ y h1 h2 =>
  maxBisim_func hCA hZF' hZF y x₁ x₂ (maxBisim_symm hCA hZF hZF' h1) (maxBisim_symm hCA hZF hZF' h2)

-- Key lemma: MaxBisim maps every V_α in (V, E) to V'_{π(α)} in (V', E')!
private lemma maxBisim_vrel_total {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop}
    {V' : H.Dom → Prop} {E' : H.Dom → H.Dom → Prop}
    (hZF : SatisfiesZF2Base H V E) (hZF' : SatisfiesZF2Base H V' E')
    {π : H.Dom → H.Dom → Prop} (hπc : H.Cls2 π) (hπ : IsOrdIso V E V' E' π) :
    ∀ α a, VRel V E α a → ∃ a', MaxBisim V E V' E' a a' := by
  -- Show by Found² on Ord(V, E) that for all α ∈ Ord(V, E), V_α and V'_{π(α)} are bisimilar
  have hOrd : H.Cls1 (IsOrd V E) := ord_cls1 hCA hZF
  have hVR : H.Cls2 (VRel V E) := vrel_cls2 hCA hZF
  have hVR' : H.Cls2 (VRel V' E') := vrel_cls2 hCA hZF'
  have hR : H.Cls2 (MaxBisim V E V' E') := maxBisim_cls2 hCA hZF hZF'
  -- First, prove for all α ∈ Ord(V, E): ∀ a, VRel V E α a → ∀ α', π α α' → ∀ a', VRel V' E' α' a' → MaxBisim V E V' E' a a'
  suffices hmain : ∀ α, IsOrd V E α →
      ∀ a α' a', VRel V E α a → π α α' → VRel V' E' α' a' → MaxBisim V E V' E' a a' by
    intro α a hVRa
    have hαOrd : IsOrd V E α := (vrel_isRankHier hCA hZF α a hVRa).1
    obtain ⟨α', hπα', _⟩ := hπ.2.1 α hαOrd
    have hα'Ord : IsOrd V' E' α' := (hπ.1 α α' hπα').2
    obtain ⟨a', hVR'a'⟩ := vrel_total hCA hZF' α' hα'Ord
    exact ⟨a', hmain α hαOrd a α' a' hVRa hπα' hVR'a'⟩
  apply Classical.byContradiction
  intro hnot
  let X : H.Dom → Prop := fun α =>
    IsOrd V E α ∧ ∃ a α' a', VRel V E α a ∧ π α α' ∧ VRel V' E' α' a' ∧ ¬ MaxBisim V E V' E' a a'
  have hX : H.Cls1 X := by
    let φ : SOLForm := sAnd (.app1 1 0)
      (sEx0 (sEx0 (sEx0 (sAnd (.app2 0 3 2) (sAnd (.app2 1 3 1)
        (sAnd (.app2 2 1 0) (sNot (.app2 3 2 0))))))))
    obtain ⟨e, _, _⟩ := hZF.2.2.2.2.1
    have h := hCA.1 φ (mkEnv0 e e e) (mkEnv1 V (IsOrd V E))
      (mkEnv2 (VRel V E) π (VRel V' E') (MaxBisim V E V' E'))
      (mkEnv1_cls hZF.1 hOrd) (mkEnv2_cls hVR hπc hVR' hR)
    exact cls1_of_equiv h fun α => by
      simp only [φ, sat_sAnd, sat_sEx0, sat_sNot, SOLSat, extendEnv, mkEnv1, mkEnv2, X]
  have hex : ∃ α, V α ∧ X α := by
    have : ∃ α, IsOrd V E α ∧ ∃ a α' a', VRel V E α a ∧ π α α' ∧ VRel V' E' α' a' ∧ ¬ MaxBisim V E V' E' a a' :=
      Classical.byContradiction fun h => hnot fun α hα a α' a' h1 h2 h3 =>
        Classical.byContradiction fun hnr => h ⟨α, hα, a, α', a', h1, h2, h3, hnr⟩
    obtain ⟨α, hα, rest⟩ := this
    exact ⟨α, hα.1, hα, rest⟩
  obtain ⟨α, _, ⟨hαOrd, a, α', a', hVRa, hπα', hVR'a', hnotR⟩, hαMin⟩ :=
    hZF.2.2.2.2.2.2.2.2.2.2 X hX hex
  -- Every β ∈ α has MaxBisim (V_β) (V'_{π(β)})!
  have hbelow : ∀ β b β' b', E β α → VRel V E β b → π β β' → VRel V' E' β' b' →
      MaxBisim V E V' E' b b' := by
    intro β b β' b' hβα h1 h2 h3
    exact Classical.byContradiction fun hnr =>
      hαMin β hβα ⟨ord_mem_isOrd hCA hZF hαOrd hβα, b, β', b', h1, h2, h3, hnr⟩
  -- Every z ∈ a is bisimilar to some z' ∈ a', and vice versa!
  have hforth : ∀ z, E z a → ∃ z', E' z' a' ∧
      (∀ u, E u z → ∃ v, E' v z' ∧ MaxBisim V E V' E' u v) ∧
      (∀ v, E' v z' → ∃ u, E u z ∧ MaxBisim V E V' E' u v) := by
    intro z hza
    have hzV := (hZF.2.2.1 z a hza).1
    obtain ⟨β, hβα, b, hVRb, hsub⟩ := ((vrel_isRankHier hCA hZF α a hVRa).2.2.2 z hzV).mp hza
    have hβOrd := ord_mem_isOrd hCA hZF hαOrd hβα
    obtain ⟨β', hπβ', _⟩ := hπ.2.1 β hβOrd
    have hβ'α' : E' β' α' := (hπ.2.2.2 β α β' α' hπβ' hπα').mp hβα
    obtain ⟨b', hVR'b'⟩ := vrel_total hCA hZF' β' (hπ.1 β β' hπβ').2
    have hRbb' : MaxBisim V E V' E' b b' := hbelow β b β' b' hβα hVRb hπβ' hVR'b'
    have hb'V' := (vrel_isRankHier hCA hZF' β' b' hVR'b').2.1
    -- Use Sep² in (V', E') on b' with class Y v := ∃ u, E u z ∧ MaxBisim u v
    let Y : H.Dom → Prop := fun v => ∃ u, E u z ∧ MaxBisim V E V' E' u v
    have hY : H.Cls1 Y := by
      let φ : SOLForm := sEx0 (sAnd (.app2 1 0 2) (.app2 0 0 1))
      have h := hCA.1 φ (mkEnv0 z z z) (mkEnv1 V V') (mkEnv2 (MaxBisim V E V' E') E E' E)
        (mkEnv1_cls hZF.1 hZF'.1) (mkEnv2_cls hR hZF.2.1 hZF'.2.1 hZF.2.1)
      exact cls1_of_equiv h fun v => by
        simp only [φ, sat_sEx0, sat_sAnd, SOLSat, extendEnv, mkEnv0, mkEnv2, Y]
    obtain ⟨z', hz'V', hz'⟩ := hZF'.2.2.2.2.2.2.2.2.1 Y hY b' hb'V'
    have hz'a' : E' z' a' :=
      ((vrel_isRankHier hCA hZF' α' a' hVR'a').2.2.2 z' hz'V').mpr
        ⟨β', hβ'α', b', hVR'b', fun v hvz' => ((hz' v).mp hvz').1⟩
    refine ⟨z', hz'a', ?_, ?_⟩
    · intro u huz
      have hub : E u b := hsub u huz
      obtain ⟨v, hvb', hRuv⟩ := (maxBisim_isBisim b b' hRbb').2.2.1 u hub
      exact ⟨v, (hz' v).mpr ⟨hvb', u, huz, hRuv⟩, hRuv⟩
    · intro v hvz'
      obtain ⟨_, u, huz, hRuv⟩ := (hz' v).mp hvz'
      exact ⟨u, huz, hRuv⟩
  have hback : ∀ z', E' z' a' → ∃ z, E z a ∧
      (∀ u, E u z → ∃ v, E' v z' ∧ MaxBisim V E V' E' u v) ∧
      (∀ v, E' v z' → ∃ u, E u z ∧ MaxBisim V E V' E' u v) := by
    intro z' hz'a'
    have hz'V' := (hZF'.2.2.1 z' a' hz'a').1
    obtain ⟨β', hβ'α', b', hVR'b', hsub'⟩ := ((vrel_isRankHier hCA hZF' α' a' hVR'a').2.2.2 z' hz'V').mp hz'a'
    have hβ'Ord := ord_mem_isOrd hCA hZF' (hπ.1 α α' hπα').2 hβ'α'
    obtain ⟨β, hπβ', _⟩ := hπ.2.2.1 β' hβ'Ord
    have hβα : E β α := (hπ.2.2.2 β α β' α' hπβ' hπα').mpr hβ'α'
    obtain ⟨b, hVRb⟩ := vrel_total hCA hZF β (hπ.1 β β' hπβ').1
    have hRbb' : MaxBisim V E V' E' b b' := hbelow β b β' b' hβα hVRb hπβ' hVR'b'
    have hbV := (vrel_isRankHier hCA hZF β b hVRb).2.1
    let Y : H.Dom → Prop := fun u => ∃ v, E' v z' ∧ MaxBisim V E V' E' u v
    have hY : H.Cls1 Y := by
      let φ : SOLForm := sEx0 (sAnd (.app2 1 0 2) (.app2 0 1 0))
      have h := hCA.1 φ (mkEnv0 z' z' z') (mkEnv1 V V') (mkEnv2 (MaxBisim V E V' E') E' E E)
        (mkEnv1_cls hZF.1 hZF'.1) (mkEnv2_cls hR hZF'.2.1 hZF.2.1 hZF.2.1)
      exact cls1_of_equiv h fun u => by
        simp only [φ, sat_sEx0, sat_sAnd, SOLSat, extendEnv, mkEnv0, mkEnv2, Y]
    obtain ⟨z, hzV, hz⟩ := hZF.2.2.2.2.2.2.2.2.1 Y hY b hbV
    have hza : E z a :=
      ((vrel_isRankHier hCA hZF α a hVRa).2.2.2 z hzV).mpr
        ⟨β, hβα, b, hVRb, fun u huz => ((hz u).mp huz).1⟩
    refine ⟨z, hza, ?_, ?_⟩
    · intro u huz
      obtain ⟨_, v, hvz', hRuv⟩ := (hz u).mp huz
      exact ⟨v, hvz', hRuv⟩
    · intro v hvz'
      have hvb' : E' v b' := hsub' v hvz'
      obtain ⟨u, hub, hRuv⟩ := (maxBisim_isBisim b b' hRbb').2.2.2 v hvb'
      exact ⟨u, (hz u).mpr ⟨hub, v, hvz', hRuv⟩, hRuv⟩
  -- Now extend MaxBisim with all (z, z') ∈ a × a' that are R-bisimilar, plus (a, a')!
  let S : H.Dom → H.Dom → Prop := fun x y =>
    MaxBisim V E V' E' x y ∨
    (E x a ∧ E' y a' ∧
      (∀ u, E u x → ∃ v, E' v y ∧ MaxBisim V E V' E' u v) ∧
      (∀ v, E' v y → ∃ u, E u x ∧ MaxBisim V E V' E' u v)) ∨
    (x = a ∧ y = a')
  have hS_cls2 : H.Cls2 S := by
    let φ_mid : SOLForm :=
      sAnd (.app2 1 1 2) (sAnd (.app2 2 0 3)
        (sAnd (.all0 (.imp (.app2 1 0 2) (sEx0 (sAnd (.app2 2 0 2) (.app2 0 1 0)))))
              (.all0 (.imp (.app2 2 0 1) (sEx0 (sAnd (.app2 1 0 3) (.app2 0 0 1)))))))
    let φ : SOLForm := sOr (.app2 0 1 0) (sOr φ_mid (sAnd (.eq 1 2) (.eq 0 3)))
    have h := hCA.2 φ (mkEnv0 a a' a) (mkEnv1 V V') (mkEnv2 (MaxBisim V E V' E') E E' E)
      (mkEnv1_cls hZF.1 hZF'.1) (mkEnv2_cls hR hZF.2.1 hZF'.2.1 hZF.2.1)
    exact cls2_of_equiv h fun x y => by
      simp only [φ, φ_mid, sat_sOr, sat_sAnd, sat_sEx0, SOLSat, extendEnv, mkEnv0, mkEnv2, S]
  have hS_bisim : IsBisim V E V' E' S := by
    intro x y hxy
    rcases hxy with hRxy | ⟨hxa, hya', hf, hb⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hx, hy, hf, hb⟩ := maxBisim_isBisim x y hRxy
      exact ⟨hx, hy,
        fun u hux => let ⟨v, hvy, h⟩ := hf u hux; ⟨v, hvy, Or.inl h⟩,
        fun v hvy => let ⟨u, hux, h⟩ := hb v hvy; ⟨u, hux, Or.inl h⟩⟩
    · exact ⟨(hZF.2.2.1 x a hxa).1, (hZF'.2.2.1 y a' hya').1,
        fun u hux => let ⟨v, hvy, h⟩ := hf u hux; ⟨v, hvy, Or.inl h⟩,
        fun v hvy => let ⟨u, hux, h⟩ := hb v hvy; ⟨u, hux, Or.inl h⟩⟩
    · exact ⟨(vrel_isRankHier hCA hZF α x hVRa).2.1, (vrel_isRankHier hCA hZF' α' y hVR'a').2.1,
        fun z hza => let ⟨z', hz'a', hf, hb⟩ := hforth z hza; ⟨z', hz'a', Or.inr (Or.inl ⟨hza, hz'a', hf, hb⟩)⟩,
        fun z' hz'a' => let ⟨z, hza, hf, hb⟩ := hback z' hz'a'; ⟨z, hza, Or.inr (Or.inl ⟨hza, hz'a', hf, hb⟩)⟩⟩
  exact hnotR ⟨S, hS_cls2, hS_bisim, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

private lemma part1_zf2base (H : HenkinFrame) (hCA : SatisfiesCA H)
    (V : H.Dom → Prop) (E : H.Dom → H.Dom → Prop)
    (V' : H.Dom → Prop) (E' : H.Dom → H.Dom → Prop)
    (hZF : SatisfiesZF2Base H V E) (hZF' : SatisfiesZF2Base H V' E')
    (hOrdIso : ∃ π : H.Dom → H.Dom → Prop, H.Cls2 π ∧ IsOrdIso V E V' E' π) :
    ∃ R : H.Dom → H.Dom → Prop, H.Cls2 R ∧ IsSetIso V E V' E' R ∧
      ∀ R' : H.Dom → H.Dom → Prop, H.Cls2 R' → IsSetIso V E V' E' R' →
        ∀ x y, R' x y ↔ R x y := by
  obtain ⟨π, hπc, hπ⟩ := hOrdIso
  let R := MaxBisim V E V' E'
  have hRc : H.Cls2 R := maxBisim_cls2 hCA hZF hZF'
  have hfunc := maxBisim_func hCA hZF hZF'
  have hinj := maxBisim_inj hCA hZF hZF'
  have htot : ∀ x, V x → ∃ y, R x y := by
    intro x hx
    obtain ⟨α, a, hVRa, hxa⟩ := every_set_in_vrel hCA hZF x hx
    obtain ⟨a', hRaa'⟩ := maxBisim_vrel_total hCA hZF hZF' hπc hπ α a hVRa
    obtain ⟨y, _, hRxy⟩ := (maxBisim_isBisim a a' hRaa').2.2.1 x hxa
    exact ⟨y, hRxy⟩
  -- Inverse π⁻¹ for surjectivity
  let πinv : H.Dom → H.Dom → Prop := fun y x => π x y
  have hπinvc : H.Cls2 πinv := by
    obtain ⟨e, _, _⟩ := hZF.2.2.2.2.1
    have h1 := hCA.2 (.app2 0 0 1) (mkEnv0 e e e) (mkEnv1 V V') (mkEnv2 π E E' E)
      (mkEnv1_cls hZF.1 hZF'.1) (mkEnv2_cls hπc hZF.2.1 hZF'.2.1 hZF.2.1)
    exact cls2_of_equiv h1 fun y x => by simp [SOLSat, extendEnv, mkEnv2, πinv]
  have hπinv : IsOrdIso V' E' V E πinv :=
    ⟨fun y x h => ⟨(hπ.1 x y h).2, (hπ.1 x y h).1⟩,
     hπ.2.2.1, hπ.2.1,
     fun y₁ y₂ x₁ x₂ h1 h2 => (hπ.2.2.2 x₁ x₂ y₁ y₂ h1 h2).symm⟩
  have hsurj : ∀ y, V' y → ∃ x, R x y := by
    intro y hy
    obtain ⟨α', a', hVR'a', hya'⟩ := every_set_in_vrel hCA hZF' y hy
    obtain ⟨a, hRa'a⟩ := maxBisim_vrel_total hCA hZF' hZF hπinvc hπinv α' a' hVR'a'
    obtain ⟨x, _, hRyx⟩ := (maxBisim_isBisim a' a hRa'a).2.2.1 y hya'
    exact ⟨x, maxBisim_symm hCA hZF' hZF hRyx⟩
  have hR_iso : IsSetIso V E V' E' R := by
    refine ⟨fun x y h => ⟨(maxBisim_isBisim x y h).1, (maxBisim_isBisim x y h).2.1⟩,
            fun x hx => let ⟨y, hy⟩ := htot x hx; ⟨y, hy, fun y' hy' => hfunc x y' y hy' hy⟩,
            fun y hy => let ⟨x, hx⟩ := hsurj y hy; ⟨x, hx, fun x' hx' => hinj x' x y hx' hx⟩,
            fun x₁ x₂ y₁ y₂ h1 h2 => ⟨?_, ?_⟩⟩
    · intro h12
      obtain ⟨y₁', hy₁'2, h1'⟩ := (maxBisim_isBisim x₂ y₂ h2).2.2.1 x₁ h12
      rw [hfunc x₁ y₁ y₁' h1 h1']
      exact hy₁'2
    · intro h12
      obtain ⟨x₁', hx₁'2, h1'⟩ := (maxBisim_isBisim x₂ y₂ h2).2.2.2 y₁ h12
      rw [hinj x₁ x₁' y₁ h1 h1']
      exact hx₁'2
  refine ⟨R, hRc, hR_iso, fun R' hR'c hR' x y => ?_⟩
  have hR'_bisim : IsBisim V E V' E' R' := by
    intro a b hab
    refine ⟨(hR'.1 a b hab).1, (hR'.1 a b hab).2, ?_, ?_⟩
    · intro u hua
      obtain ⟨v, huv, _⟩ := hR'.2.1 u (hZF.2.2.1 u a hua).1
      exact ⟨v, (hR'.2.2.2 u a v b huv hab).mp hua, huv⟩
    · intro v hvb
      obtain ⟨u, huv, _⟩ := hR'.2.2.1 v (hZF'.2.2.1 v b hvb).1
      exact ⟨u, (hR'.2.2.2 u a v b huv hab).mpr hvb, huv⟩
  constructor
  · intro hR'xy; exact ⟨R', hR'c, hR'_bisim, hR'xy⟩
  · intro hRxy
    obtain ⟨y', hR'xy', _⟩ := hR'.2.1 x (hR_iso.1 x y hRxy).1
    have heq : y' = y := hfunc x y' y ⟨R', hR'c, hR'_bisim, hR'xy'⟩ hRxy
    rwa [← heq]

-- ============================================================================
-- Section 4: First-Order Elementary Equivalence & External Non-Categoricity
-- ============================================================================

private lemma fosat_iso {D₁ D₂ : Type} {V₁ : D₁ → Prop} {E₁ : D₁ → D₁ → Prop}
    {V₂ : D₂ → Prop} {E₂ : D₂ → D₂ → Prop} {R : D₁ → D₂ → Prop}
    (hR : IsSetIso V₁ E₁ V₂ E₂ R) :
    ∀ (φ : FOForm) (k : Nat) (ρ₁ : Nat → D₁) (ρ₂ : Nat → D₂),
      IsFOSentenceAt k φ → (∀ i, i < k → R (ρ₁ i) (ρ₂ i)) →
      (FOSat V₁ E₁ ρ₁ φ ↔ FOSat V₂ E₂ ρ₂ φ) := by
  intro φ
  induction φ with
  | eq i j =>
    intro k ρ₁ ρ₂ ⟨hi, hj⟩ hρ
    simp only [FOSat]
    have h1 := hρ i hi; have h2 := hρ j hj
    constructor
    · intro heq; rw [heq] at h1
      obtain ⟨y, hy, huniq⟩ := hR.2.1 (ρ₁ j) (hR.1 _ _ h1).1
      exact (huniq _ h1).trans (huniq _ h2).symm
    · intro heq; rw [heq] at h1
      obtain ⟨x, hx, huniq⟩ := hR.2.2.1 (ρ₂ j) (hR.1 _ _ h1).2
      exact (huniq _ h1).trans (huniq _ h2).symm
  | mem i j =>
    intro k ρ₁ ρ₂ ⟨hi, hj⟩ hρ
    simp only [FOSat]
    exact hR.2.2.2 (ρ₁ i) (ρ₁ j) (ρ₂ i) (ρ₂ j) (hρ i hi) (hρ j hj)
  | bot =>
    intro _ _ _ _ _; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro k ρ₁ ρ₂ ⟨hφ, hψ⟩ hρ
    simp only [FOSat]
    rw [ihφ k ρ₁ ρ₂ hφ hρ, ihψ k ρ₁ ρ₂ hψ hρ]
  | all φ ih =>
    intro k ρ₁ ρ₂ hφ hρ
    simp only [FOSat]
    constructor
    · intro h x₂ hx₂
      obtain ⟨x₁, hx₁, _⟩ := hR.2.2.1 x₂ hx₂
      exact (ih (k + 1) (extendEnv ρ₁ x₁) (extendEnv ρ₂ x₂) hφ (fun i hi => by
        cases i with
        | zero => exact hx₁
        | succ j => exact hρ j (Nat.lt_of_succ_lt_succ hi))).mp (h x₁ (hR.1 _ _ hx₁).1)
    · intro h x₁ hx₁
      obtain ⟨x₂, hx₂, _⟩ := hR.2.1 x₁ hx₁
      exact (ih (k + 1) (extendEnv ρ₁ x₁) (extendEnv ρ₂ x₂) hφ (fun i hi => by
        cases i with
        | zero => exact hx₂
        | succ j => exact hρ j (Nat.lt_of_succ_lt_succ hi))).mpr (h x₂ (hR.1 _ _ hx₂).2)

private lemma foholds_of_iso {D₁ D₂ : Type} {V₁ : D₁ → Prop} {E₁ : D₁ → D₁ → Prop}
    {V₂ : D₂ → Prop} {E₂ : D₂ → D₂ → Prop} {R : D₁ → D₂ → Prop}
    (hR : IsSetIso V₁ E₁ V₂ E₂ R) {φ : FOForm} (hφ : IsFOSentenceAt 0 φ) :
    FOHolds V₁ E₁ φ ↔ FOHolds V₂ E₂ φ := by
  constructor
  · intro h ρ₂ hρ₂
    let ρ₁ : Nat → D₁ := fun i => Classical.choose (hR.2.2.1 (ρ₂ i) (hρ₂ i))
    have hρ₁ : ∀ i, V₁ (ρ₁ i) := fun i => (hR.1 _ _ (Classical.choose_spec (hR.2.2.1 (ρ₂ i) (hρ₂ i))).1).1
    exact (fosat_iso hR φ 0 ρ₁ ρ₂ hφ (fun _ hi => False.elim (Nat.not_lt_zero _ hi))).mp (h ρ₁ hρ₁)
  · intro h ρ₁ hρ₁
    let ρ₂ : Nat → D₂ := fun i => Classical.choose (hR.2.1 (ρ₁ i) (hρ₁ i))
    have hρ₂ : ∀ i, V₂ (ρ₂ i) := fun i => (hR.1 _ _ (Classical.choose_spec (hR.2.1 (ρ₁ i) (hρ₁ i))).1).2
    exact (fosat_iso hR φ 0 ρ₁ ρ₂ hφ (fun _ hi => False.elim (Nat.not_lt_zero _ hi))).mpr (h ρ₂ hρ₂)

-- ============================================================================
-- Section 5: Concrete Ackermann Model `HFHenkin`
-- ============================================================================

private lemma memHF_lt {m n : Nat} (h : memHF m n) : m < n := by
  unfold memHF at h
  have h1 : 2 ^ m ≤ n := Nat.ge_two_pow_of_testBit h
  have h2 : m < 2 ^ m := Nat.lt_two_pow_self
  omega

private lemma testBit_one_iff (n : Nat) : Nat.testBit 1 n = true ↔ n = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have : Nat.testBit 1 (m + 1) = false := by
      simp only [Nat.testBit, Nat.shiftRight_succ]
      have hle : 1 >>> m ≤ 1 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      have h0 : 1 >>> m / 2 = 0 := Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hle (by omega))
      simp [h0]
    simp [this]

private lemma hf_bit_sum (P : Nat → Prop) :
    ∀ k : Nat, ∃ s : Nat, ∀ z : Nat, memHF z s ↔ z < k ∧ P z := by
  intro k
  induction k with
  | zero =>
    exact ⟨0, fun z => by simp [memHF]⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    rcases Classical.em (P k) with hPk | hPk
    · refine ⟨s ||| (1 <<< k), fun z => ?_⟩
      simp only [memHF, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, testBit_one_iff]
      rw [show (s.testBit z = true) ↔ memHF z s from Iff.rfl, hs z]
      constructor
      · rintro (⟨hzk, hPz⟩ | ⟨hkz, hsub⟩)
        · exact ⟨Nat.lt_succ_of_lt hzk, hPz⟩
        · have : z = k := by omega
          subst this; exact ⟨Nat.lt_succ_self _, hPk⟩
      · rintro ⟨hzk1, hPz⟩
        by_cases hzk : z < k
        · exact Or.inl ⟨hzk, hPz⟩
        · have : z = k := by omega
          subst this; exact Or.inr ⟨Nat.le_refl _, by omega⟩
    · refine ⟨s, fun z => ?_⟩
      rw [hs z]
      constructor
      · rintro ⟨hzk, hPz⟩; exact ⟨Nat.lt_succ_of_lt hzk, hPz⟩
      · rintro ⟨hzk1, hPz⟩
        by_cases hzk : z < k
        · exact ⟨hzk, hPz⟩
        · have : z = k := by omega
          subst this; exact False.elim (hPk hPz)

private lemma nat_min (X : Nat → Prop) : (∃ x, X x) → ∃ m, X m ∧ ∀ z, z < m → ¬ X z := by
  rintro ⟨x, hx⟩
  induction x using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ z, z < n ∧ X z
    · obtain ⟨z, hzn, hz⟩ := h
      exact ih z hzn hz
    · exact ⟨n, hx, fun z hzn hz => h ⟨z, hzn, hz⟩⟩

private lemma hf_zf2base : SatisfiesZF2Base HFHenkin (fun _ => True) memHF := by
  refine ⟨trivial, trivial, fun _ _ _ => ⟨trivial, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Extensionality
    intro (x : Nat) (y : Nat) _ _ h
    apply Nat.eq_of_testBit_eq
    intro z
    have hz := h z trivial
    unfold memHF at hz
    cases hx : Nat.testBit x z <;> cases hy : Nat.testBit y z <;> simp_all
  · -- Empty set
    exact ⟨(0 : Nat), trivial, fun (z : Nat) h => by simp [memHF] at h⟩
  · -- Pairing
    intro (a : Nat) (b : Nat) _ _
    refine ⟨((1 <<< a) ||| (1 <<< b) : Nat), trivial, fun (z : Nat) => ?_⟩
    simp only [memHF, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, testBit_one_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h2) h1)
      · exact Or.inr (Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h2) h1)
    · rintro (rfl | rfl)
      · exact Or.inl ⟨Nat.le_refl _, Nat.sub_self _⟩
      · exact Or.inr ⟨Nat.le_refl _, Nat.sub_self _⟩
  · -- Union
    intro (a : Nat) _
    obtain ⟨u, hu⟩ := hf_bit_sum (fun z => ∃ y, memHF y a ∧ memHF z y) a
    refine ⟨u, trivial, fun (z : Nat) => ?_⟩
    rw [hu z]
    exact ⟨fun h => h.2, fun ⟨y, hya, hzy⟩ => ⟨Nat.lt_trans (memHF_lt hzy) (memHF_lt hya), y, hya, hzy⟩⟩
  · -- Power set
    intro (a : Nat) _
    obtain ⟨p, hp⟩ := hf_bit_sum (fun z => ∀ u, memHF u z → memHF u a) (a + 1)
    refine ⟨p, trivial, fun (z : Nat) _ => ?_⟩
    rw [hp z]
    refine ⟨fun h => h.2, fun hsub => ⟨?_, hsub⟩⟩
    have hle : z ≤ a := by
      have hband : z &&& a = z := by
        apply Nat.eq_of_testBit_eq
        intro u
        rw [Nat.testBit_and]
        cases hzu : Nat.testBit z u
        · simp
        · exact hsub u hzu
      rw [← hband]
      exact Nat.and_le_right
    omega
  · -- Sep²
    intro (X : Nat → Prop) _ (a : Nat) _
    obtain ⟨s, hs⟩ := hf_bit_sum (fun z => memHF z a ∧ X z) a
    refine ⟨s, trivial, fun (z : Nat) => ?_⟩
    rw [hs z]
    exact ⟨fun h => h.2, fun h => ⟨memHF_lt h.1, h⟩⟩
  · -- Rep²
    intro (R : Nat → Nat → Prop) _ (a : Nat) _ hfunc
    let f : Nat → Nat := fun x =>
      if hx : Nat.testBit a x = true then Classical.choose (hfunc x hx) else 0
    have hbound : ∀ k : Nat, ∃ M : Nat, ∀ x, x < k → f x < M := by
      intro k
      induction k with
      | zero => exact ⟨0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
      | succ k ih =>
        obtain ⟨M, hM⟩ := ih
        exact ⟨max M (f k + 1), fun x hx => by
          by_cases hxk : x < k
          · exact Nat.lt_of_lt_of_le (hM x hxk) (Nat.le_max_left _ _)
          · have : x = k := by omega
            subst this; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)⟩
    obtain ⟨M, hM⟩ := hbound a
    obtain ⟨b, hb⟩ := hf_bit_sum (fun y => ∃ x, memHF x a ∧ R x y) M
    refine ⟨b, trivial, fun (y : Nat) => ?_⟩
    rw [hb y]
    constructor
    · exact fun h => h.2
    · rintro ⟨x, hxa, hRxy⟩
      have hfx : f x = y := by
        have h1 : f x = Classical.choose (hfunc x hxa) := dif_pos hxa
        rw [h1]
        have hspec := Classical.choose_spec (hfunc x hxa)
        exact (hspec.2.2 y trivial hRxy).symm
      exact ⟨hfx ▸ hM x (memHF_lt hxa), x, hxa, hRxy⟩
  · -- Found²
    intro (X : Nat → Prop) _ ⟨(x : Nat), _, hXx⟩
    obtain ⟨m, hm, hmin⟩ := nat_min X ⟨x, hXx⟩
    exact ⟨m, trivial, hm, fun (z : Nat) hzm => hmin z (memHF_lt hzm)⟩

private lemma hf_not_inf : ¬ SatisfiesInf (fun _ : Nat => True) memHF := by
  rintro ⟨w, _, ⟨e, hew, _⟩, hsucc⟩
  have hge : ∀ k : Nat, ∃ x : Nat, memHF x w ∧ k ≤ x := by
    intro k
    induction k with
    | zero => exact ⟨e, hew, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨x, hxw, hkx⟩ := ih
      obtain ⟨s, hsw, hs⟩ := hsucc x hxw
      have hxs : memHF x s := (hs x).mpr (Or.inr rfl)
      have hlt : x < s := memHF_lt hxs
      exact ⟨s, hsw, by omega⟩
  obtain ⟨x, hxw, hwx⟩ := hge w
  have hlt : x < w := memHF_lt hxw
  omega

-- ============================================================================
-- Main theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_289190.main := by
  refine ⟨part1_zf2base, ?_, ?_, ?_, ?_, ?_⟩
  · -- ZFC² internal categoricity
    intro H hCA V E V' E' hZFC hZFC' hOrdIso
    exact part1_zf2base H hCA V E V' E' hZFC.1 hZFC'.1 hOrdIso
  · -- Internal elementary equivalence
    intro H hCA V E V' E' hZFC hZFC' hOrdIso φ hφ
    obtain ⟨R, _, hR_iso, _⟩ := part1_zf2base H hCA V E V' E' hZFC.1 hZFC'.1 hOrdIso
    exact foholds_of_iso hR_iso hφ
  · -- FullHenkinFrame satisfies CA
    intro D; exact ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  · -- External non-categoricity
    intro H₁ H₂ V₁ E₁ V₂ E₂ ⟨φ, hφ, h1, h2⟩ ⟨R, hR⟩
    exact h2 ((foholds_of_iso hR hφ).mp h1)
  · -- Concrete Ackermann HFHenkin
    refine ⟨⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩,
            hf_zf2base, hf_not_inf, ?_, ?_⟩
    · intro V' E' hZF' ⟨π, hπ⟩
      obtain ⟨R, _, hR, huniq⟩ := part1_zf2base HFHenkin
        ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
        (fun _ => True) memHF V' E' hf_zf2base hZF' ⟨π, trivial, hπ⟩
      exact ⟨R, hR, fun R' hR' => huniq R' trivial hR'⟩
    · intro H V E hZFC ⟨R, hR⟩
      -- Transfer SatisfiesInf V E back to HFHenkin
      obtain ⟨w₂, hw₂, ⟨e₂, he₂w₂, he₂⟩, hsucc₂⟩ := hZFC.2.1
      obtain ⟨w₁, hRw, _⟩ := hR.2.2.1 w₂ hw₂
      obtain ⟨e₁, hRe, _⟩ := hR.2.2.1 e₂ (hZFC.1.2.2.1 e₂ w₂ he₂w₂).1
      apply hf_not_inf
      refine ⟨w₁, trivial, ⟨e₁, (hR.2.2.2 e₁ w₁ e₂ w₂ hRe hRw).mpr he₂w₂, fun z₁ hz₁ => ?_⟩, ?_⟩
      · obtain ⟨z₂, hRz, _⟩ := hR.2.1 z₁ trivial
        exact he₂ z₂ ((hR.2.2.2 z₁ e₁ z₂ e₂ hRz hRe).mp hz₁)
      · intro x₁ hx₁w₁
        obtain ⟨x₂, hRx, _⟩ := hR.2.1 x₁ trivial
        have hx₂w₂ : E x₂ w₂ := (hR.2.2.2 x₁ w₁ x₂ w₂ hRx hRw).mp hx₁w₁
        obtain ⟨s₂, hs₂w₂, hs₂⟩ := hsucc₂ x₂ hx₂w₂
        obtain ⟨s₁, hRs, _⟩ := hR.2.2.1 s₂ (hZFC.1.2.2.1 s₂ w₂ hs₂w₂).1
        refine ⟨s₁, (hR.2.2.2 s₁ w₁ s₂ w₂ hRs hRw).mpr hs₂w₂, fun z₁ => ?_⟩
        obtain ⟨z₂, hRz, _⟩ := hR.2.1 z₁ trivial
        rw [hR.2.2.2 z₁ s₁ z₂ s₂ hRz hRs, hs₂ z₂, ← hR.2.2.2 z₁ x₁ z₂ x₂ hRz hRx]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · rw [h] at hRz
            obtain ⟨x₁', _, huniq⟩ := hR.2.2.1 x₂ (hR.1 x₁ x₂ hRx).2
            exact Or.inr ((huniq z₁ hRz).trans (huniq x₁ hRx).symm)
        · rintro (h | rfl)
          · exact Or.inl h
          · obtain ⟨z₂', _, huniq⟩ := hR.2.1 z₁ trivial
            exact Or.inr ((huniq z₂ hRz).trans (huniq x₂ hRx).symm)
