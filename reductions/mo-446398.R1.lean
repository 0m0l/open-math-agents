import OMAStatements.S_mo_446398

-- Credit: @bigdegenenergy
namespace OMA.R_mo_446398_R1

open OMA.S_mo_446398 Filter Topology

/-- Triangular form of the nilpotent in any basis adapted to the flag. -/
def H1 : Prop := ∀ x y, frame x y →
  (stableFlag (line x) (plane x y) ↔ springer x y)

/-- Local recovery of homogeneous coordinates, in the sequential form needed
for the quotient topology.  A nonzero lower transverse projection of one of
 the two basis vectors gives a local frame for the base direction. -/
def H2 : Prop := ∀ x y, springer x y → ∀ X Y, tends X x → tends Y y →
  (∀ᶠ i in atTop, springer (X i) (Y i)) →
  ∃ m n a r b l, atlas m n a r b l ∧ (line x, plane x y) = flag m n a r b l ∧
  ∃ M N A R B K : ℕ → ℂ, Tendsto M atTop (𝓝 m) ∧ Tendsto N atTop (𝓝 n) ∧
    Tendsto A atTop (𝓝 a) ∧ Tendsto R atTop (𝓝 r) ∧ Tendsto B atTop (𝓝 b) ∧
    Tendsto K atTop (𝓝 l) ∧ ∀ᶠ i in atTop, atlas (M i) (N i) (A i) (R i) (B i) (K i) ∧
      (line (X i), plane (X i) (Y i)) = flag (M i) (N i) (A i) (R i) (B i) (K i)

/-- Local choice of an independent second frame vector in homogeneous
coordinates: use the upper generator when r is nonzero and the lower
 generator near r = 0. -/
def H3 : Prop := ∀ m n a r b l, atlas m n a r b l → ∀ M N A R B K : ℕ → ℂ,
  Tendsto M atTop (𝓝 m) → Tendsto N atTop (𝓝 n) → Tendsto A atTop (𝓝 a) →
  Tendsto R atTop (𝓝 r) → Tendsto B atTop (𝓝 b) → Tendsto K atTop (𝓝 l) →
  (∀ᶠ i in atTop, atlas (M i) (N i) (A i) (R i) (B i) (K i)) →
  ∃ x y, springer x y ∧ (line x, plane x y) = flag m n a r b l ∧
  ∃ X Y, tends X x ∧ tends Y y ∧ ∀ᶠ i in atTop, springer (X i) (Y i) ∧
    (line (X i), plane (X i) (Y i)) = flag (M i) (N i) (A i) (R i) (B i) (K i)

/-- Ideal of the union, and ideal of the common section. -/
def H4 : Prop := surfaceA ⊓ surfaceB = totalIdeal ∧ surfaceA ⊔ surfaceB = sectionIdeal

theorem constV (x : V) : tends (fun _ => x) x := by
  exact ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

private theorem stable_fibre (h : H1) (L P : Set V) : stableFlag L P ↔ fibre L P := by
  constructor
  · intro hs
    obtain ⟨x,y,hf,rfl,rfl⟩ := hs.1
    exact ⟨x,y,(h x y hf).1 hs,rfl,rfl⟩
  · rintro ⟨x,y,hs,rfl,rfl⟩
    exact (h x y hs.1).2 hs

private theorem fibre_coords (h : H2) (g : H3) (L P : Set V) : fibre L P ↔
    ∃ m n a r b l, atlas m n a r b l ∧ (L,P) = flag m n a r b l := by
  constructor
  · rintro ⟨x,y,hs,rfl,rfl⟩
    obtain ⟨m,n,a,r,b,l,ha,he,_⟩ := h x y hs _ _ (constV x) (constV y) (Eventually.of_forall fun _ => hs)
    exact ⟨m,n,a,r,b,l,ha,he⟩
  · rintro ⟨m,n,a,r,b,l,ha,he⟩
    obtain ⟨x,y,hs,hf,_⟩ := g m n a r b l ha _ _ _ _ _ _ tendsto_const_nhds tendsto_const_nhds
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      (Eventually.of_forall fun _ => ha)
    exact ⟨x,y,hs,congrArg Prod.fst (he.trans hf.symm),congrArg Prod.snd (he.trans hf.symm)⟩

private theorem opens (h : H2) (g : H3) (U) : frameOpen U ↔ atlasOpen U := by
  constructor
  · intro ho m n a r b l ha hu M N A R B K hM hN hA hR hB hK hi
    obtain ⟨x,y,hs,he,X,Y,hX,hY,hh⟩ := g m n a r b l ha M N A R B K hM hN hA hR hB hK hi
    have ht := ho x y hs (he.symm ▸ hu) X Y hX hY (hh.mono fun _ h' => h'.1)
    filter_upwards [hh, ht] with i h' ht'
    exact h'.2 ▸ ht'
  · intro ho x y hs hu X Y hX hY hi
    obtain ⟨m,n,a,r,b,l,ha,he,M,N,A,R,B,K,hM,hN,hA,hR,hB,hK,hh⟩ := h x y hs X Y hX hY hi
    have ht := ho m n a r b l ha (he ▸ hu) M N A R B K hM hN hA hR hB hK (hh.mono fun _ h' => h'.1)
    filter_upwards [hh, ht] with i h' ht'
    exact h'.2.symm ▸ ht'

private theorem central_der (p q r s u w : ℂ) : derivation (central p q r s u w) := by
  constructor
  · intro i j x y
    simp only [central, lin, V.mk.injEq]
    repeat' apply And.intro
    all_goals ring
  constructor
  · intro x y
    dsimp [central, scalarPart]
    ring
  · intro x y
    simp only [central, lin, crossPart, V.mk.injEq]
    repeat' apply And.intro
    all_goals ring

private theorem exceptional : exceptionalExample := by
  have hd : D = central 0 0 0 0 0 1 := by funext x; simp [D,central]
  refine ⟨hd ▸ central_der 0 0 0 0 0 1, ?_, ?_, ?_, ?_⟩
  · intro x; simp [D, zeroV]
  · exact ⟨⟨0,0,0,0,1,0,0⟩, by norm_num [D,zeroV]⟩
  · intro p q r s u w
    refine ⟨central_der .., ?_⟩
    intro x
    simp [D,central,V.mk.injEq]
    repeat' apply And.intro
    all_goals first | trivial | ring
  · intro p q r s u w h
    have hb := h ⟨0,0,1,0,0,0,0⟩
    have hc := h ⟨0,0,0,1,0,0,0⟩
    simp [central,zeroV,V.mk.injEq] at hb hc
    tauto

private theorem glue (h : H4) : gluing := by
  obtain ⟨hi,hs⟩ := h
  unfold gluing
  let A := surfaceA
  let B := surfaceB
  let f := Ideal.Quotient.lift totalIdeal ((Ideal.Quotient.mk A).prod (Ideal.Quotient.mk B))
    (by intro x hx; rw [← hi] at hx; exact Prod.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hx.1) (Ideal.Quotient.eq_zero_iff_mem.mpr hx.2))
  refine ⟨f,fun _ => rfl,?_,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    intro he
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).2
    rw [← hi]
    exact ⟨(Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).1 (congrArg Prod.fst he),
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).1 (congrArg Prod.snd he)⟩
  · intro p q
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← hs, Submodule.mem_sup]
    constructor
    · rintro ⟨c,he⟩
      obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective c
      refine ⟨p-c,(Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).1 (congrArg Prod.fst he).symm,
        c-q,(Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).1 (congrArg Prod.snd he),by ring⟩
    · rintro ⟨a,ha,b,hb,he⟩
      refine ⟨Ideal.Quotient.mk totalIdeal (p-a), Prod.ext ?_ ?_⟩
      · apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).2
        convert A.neg_mem ha using 1 <;> ring
      · apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).2
        convert hb using 1 <;> linear_combination -he

private theorem line_coords (m n a r : ℂ) (x : V) : x ∈ line (vec m n a r 0) ↔
    ∃ s, x = vec m n (s*a) (s*r) 0 := by
  have he (s : ℂ) : sm s (vec m n a r 0) = vec m n (s*a) (s*r) 0 := by
    simp [sm,vec,mul_assoc]
  simp [line,he]

private theorem plane_coords (m n b l : ℂ) (x : V) :
    x ∈ plane (vec m n 0 1 0) (vec m n b 0 l) ↔ ∃ s t, x = vec m n (t*b) s (t*l) := by
  have he (s t : ℂ) : lin s t (vec m n 0 1 0) (vec m n b 0 l) = vec m n (t*b) s (t*l) := by
    simp [lin,vec,mul_assoc]
  simp [plane,he]

private theorem cancel_pair {m n c d : ℂ} (h : nz m n) (e : c*m = d*m) (f : c*n = d*n) : c = d := by
  rcases h with h|h
  · exact mul_right_cancel₀ h e
  · exact mul_right_cancel₀ h f

private theorem recover {m n a r b l M N A R B K : ℂ}
    (h : atlas m n a r b l) (g : atlas M N A R B K)
    (he : flag m n a r b l = flag M N A R B K) : transition m n a r b l M N A R B K := by
  have hp := congrArg Prod.snd he
  have hl := congrArg Prod.fst he
  have hlow : vec M N 0 1 0 ∈ (flag M N A R B K).2 :=
    (plane_coords ..).2 ⟨1,0,by simp⟩
  have hupp : vec M N B 0 K ∈ (flag M N A R B K).2 :=
    (plane_coords ..).2 ⟨0,1,by simp⟩
  have hline : vec M N A R 0 ∈ (flag M N A R B K).1 :=
    (line_coords ..).2 ⟨1,by simp⟩
  rw [← hp] at hlow hupp
  rw [← hl] at hline
  obtain ⟨z,_,hz⟩ := (plane_coords ..).1 hlow
  have hm : M = z*m := by simpa [vec] using congrArg V.e hz
  have hn : N = z*n := by simpa [vec] using congrArg V.f hz
  subst M; subst N
  have hz0 : z ≠ 0 := by
    rintro rfl
    simpa [nz] using g.1
  obtain ⟨s,hs⟩ := (line_coords ..).1 hline
  obtain ⟨_,t,ht⟩ := (plane_coords ..).1 hupp
  have ha : A = s*a := congrArg V.a hs
  have hb : B = t*b := congrArg V.a ht
  have hr : R*z = s*r := cancel_pair h.1
    (by simpa only [vec,mul_assoc] using congrArg V.e hs)
    (by simpa only [vec,mul_assoc] using congrArg V.f hs)
  have hk : K*z = t*l := cancel_pair h.1
    (by simpa only [vec,mul_assoc] using congrArg V.c ht)
    (by simpa [vec,mul_assoc] using congrArg V.b ht)
  refine ⟨z,hz0,rfl,rfl,⟨s,?_,ha,hr⟩,t,?_,hb,hk⟩
  · rintro rfl
    simp [hz0] at ha hr
    simpa [nz,ha,hr] using g.2.1
  · rintro rfl
    simp [hz0] at hb hk
    simpa [nz,hb,hk] using g.2.2.1

private theorem rescale (m n a r b l z s t : ℂ) (hz : z ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    flag m n a r b l = flag (z*m) (z*n) (s*a) (s*r/z) (t*b) (t*l/z) := by
  apply Prod.ext
  · ext x
    change x ∈ line _ ↔ x ∈ line _
    rw [line_coords,line_coords]
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨i/s, ?_⟩
      simp [vec,V.mk.injEq]
      repeat' apply And.intro
      all_goals field_simp <;> ring
    · rintro ⟨i,rfl⟩
      refine ⟨i*s, ?_⟩
      simp [vec,V.mk.injEq]
      repeat' apply And.intro
      all_goals field_simp <;> ring
  · ext x
    change x ∈ plane _ _ ↔ x ∈ plane _ _
    rw [plane_coords,plane_coords]
    constructor
    · rintro ⟨i,j,rfl⟩
      refine ⟨i/z,j/t,?_⟩
      simp [vec,V.mk.injEq]
      repeat' apply And.intro
      all_goals field_simp <;> ring
    · rintro ⟨i,j,rfl⟩
      refine ⟨i*z,j*t,?_⟩
      simp [vec,V.mk.injEq]
      repeat' apply And.intro
      all_goals field_simp <;> ring

private theorem identify {m n a r b l M N A R B K : ℂ} (h : transition m n a r b l M N A R B K) :
    flag m n a r b l = flag M N A R B K := by
  obtain ⟨z,hz,rfl,rfl,⟨s,hs,rfl,hr⟩,t,ht,rfl,hk⟩ := h
  rw [(eq_div_iff hz).2 hr, (eq_div_iff hz).2 hk]
  exact rescale m n a r b l z s t hz hs ht

private theorem branches {m n a r b l : ℂ} (h : atlas m n a r b l) :
    (killed (flag m n a r b l).2 ↔ l = 0) ∧ (lowerLine (flag m n a r b l).1 ↔ a = 0) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hk
    have he := hk (vec m n b 0 l) ((plane_coords ..).2 ⟨0,1,by simp⟩)
    rcases h.1 with hm|hn
    · simpa [D,vec,zeroV,hm] using congrArg V.e he
    · simpa [D,vec,zeroV,hn] using congrArg V.f he
  · rintro rfl x hx
    obtain ⟨s,t,rfl⟩ := (plane_coords ..).1 hx
    simp [vec,D,zeroV]
  · intro hl
    exact hl (vec m n a r 0) ((line_coords ..).2 ⟨1,by simp⟩)
  · rintro rfl x hx
    obtain ⟨s,rfl⟩ := (line_coords ..).1 hx
    simp [vec]

private theorem section_flag {m n r b : ℂ} (hr : r ≠ 0) (hb : b ≠ 0) :
    flag m n 0 r b 0 = flag m n 0 1 1 0 := by
  apply identify
  exact ⟨1,one_ne_zero,by simp,by simp,⟨r⁻¹,inv_ne_zero hr,by simp,by simp [hr]⟩,
    b⁻¹,inv_ne_zero hb,by simp [hb],by simp⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_446398.main := by
  intro h g j k
  have coords (L P) := (stable_fibre h L P).trans (fibre_coords g j L P)
  refine ⟨exceptional,stable_fibre h,coords,?_,?_,?_,opens g j,glue k⟩
  · intro m n a r b l M N A R B K ha hb
    exact ⟨recover ha hb, identify⟩
  · intro m n a r b l ha; exact branches ha
  · intro L P
    constructor
    · rintro ⟨hf,hk,hl⟩
      obtain ⟨m,n,a,r,b,l,ha,he⟩ := (coords L P).1 hf
      have hP := congrArg Prod.snd he
      have hL := congrArg Prod.fst he
      obtain rfl := (branches ha).1.mp (hP ▸ hk)
      obtain rfl := (branches ha).2.mp (hL ▸ hl)
      exact ⟨m,n,ha.1,he.trans (section_flag (by simpa [nz] using ha.2.1) (by simpa [nz] using ha.2.2.1))⟩
    · rintro ⟨m,n,hm,he⟩
      have ha : atlas m n 0 1 1 0 := ⟨hm, Or.inr one_ne_zero, Or.inl one_ne_zero, Or.inl rfl⟩
      have hp : P = (flag m n 0 1 1 0).2 := congrArg Prod.snd he
      have hl : L = (flag m n 0 1 1 0).1 := congrArg Prod.fst he
      exact ⟨(coords L P).2 ⟨m,n,0,1,1,0,ha,he⟩, hp.symm ▸ (branches ha).1.mpr rfl,
        hl.symm ▸ (branches ha).2.mpr rfl⟩

end OMA.R_mo_446398_R1
