import OMAReductions.R_oeis_a222869_R1


/-! Hardin's three-column arrays at distance two, OEIS A222869. The labeled-board and normalization arguments are adapted
from the upstream eight-color proof for A222892 (#59225).
Two rows decompose into two triangles. In every subsequent row, the center
avoids three distinct colors, and the two outside positions avoid two colors
apiece and must differ. Sorting colors by their q36 use recovers each
normalized array and counts its injective relabelings. -/

namespace OMA.A222869
open OMA.S_oeis_a222869 Finset
open scoped Classical

abbrev q0 (n : ℕ) := Fin n × Fin 3

def q1 {n q : ℕ} (w : q0 n → Fin q) : Prop :=
  ∀ u v, Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 2 → w u ≠ w v

def q2 {n : ℕ} (w : q0 n → Fin 6) : Prop :=
  q1 w ∧ ∀ u c, c < w u → ∃ v, 3*v.1.val+v.2.val < 3*u.1.val+u.2.val ∧ w v = c

abbrev q3 (n q : ℕ) := {w : q0 n → Fin q // q1 w}

private def q4 (n : ℕ) : Fin (n+2) := ⟨n+1,by omega⟩
private def q5 (n : ℕ) : Fin (n+2) := ⟨n,by omega⟩

private def q6 {n q : ℕ} (w : q0 n → Fin q) (row : Fin 3 → Fin q) :
    q0 (n+1) → Fin q := fun (i,j) => Fin.lastCases (row j) (fun k => w (k,j)) i

private def q7 {n q : ℕ} (w : q0 (n+2) → Fin q) (f : Fin 3 → Fin q) : Prop :=
  f 0 ≠ f 2 ∧
  f 0 ≠ w (q4 n,1) ∧ f 0 ≠ w (q5 n,0) ∧
  f 2 ≠ w (q4 n,1) ∧ f 2 ≠ w (q5 n,2) ∧
  f 1 ≠ w (q4 n,0) ∧ f 1 ≠ w (q4 n,2) ∧ f 1 ≠ w (q5 n,1)

private theorem q8 {n q : ℕ} {w : q0 (n+2) → Fin q} {f : Fin 3 → Fin q}
    (hf : q7 w f) (i : Fin (n+2)) (j k : Fin 3)
    (hd : Nat.dist (n+2) i.val + Nat.dist j.val k.val = 2) : f j ≠ w (i,k) := by
  have ib := i.isLt
  obtain ⟨a,b,c,d,e,g,h,l⟩ := hf
  have idx : i=q5 n ∨ i=q4 n := by
    by_cases eq : i.val=n+1
    · exact Or.inr (Fin.ext eq)
    · left; apply Fin.ext; change (i:ℕ)=n; unfold Nat.dist at hd; omega
  rcases idx with rfl | rfl <;> fin_cases j <;> fin_cases k <;>
    norm_num [Nat.dist,q4,q5] at hd <;> first | assumption | omega

private theorem q9 {q : ℕ} {f : Fin 3 → Fin q} (hf : f 0 ≠ f 2) (j k : Fin 3)
    (hd : Nat.dist j.val k.val = 2) : f j ≠ f k := by
  fin_cases j <;> fin_cases k <;> norm_num [Nat.dist] at hd
  all_goals first | exact hf | exact hf.symm

private theorem q10 {n q : ℕ} {w : q0 (n+2) → Fin q} {f : Fin 3 → Fin q} :
    q1 (q6 w f) ↔ q1 w ∧ q7 w f := by
  constructor
  · intro hw
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ h
      simpa [q6] using hw (i.castSucc,j) (k.castSucc,l) h
    · have old (i : Fin (n+2)) (j k : Fin 3)
            (hd : Nat.dist (n+2) i.val + Nat.dist j.val k.val = 2) : f j ≠ w (i,k) := by
        simpa [q6] using hw (Fin.last (n+2),j) (i.castSucc,k) hd
      refine ⟨?_,old _ _ _ ?_,old _ _ _ ?_,old _ _ _ ?_,old _ _ _ ?_,
        old _ _ _ ?_,old _ _ _ ?_,old _ _ _ ?_⟩
      · simpa [q6] using hw (Fin.last (n+2),0) (Fin.last (n+2),2) (by simp [Nat.dist])
      all_goals simp [Nat.dist,q4,q5]
  · rintro ⟨hw,hf⟩ ⟨i,j⟩ ⟨v,k⟩ hd
    cases i using Fin.lastCases with
    | last =>
      cases v using Fin.lastCases with
      | last => simpa [q6] using q9 hf.1 j k (by simpa [Nat.dist] using hd)
      | cast v => simpa [q6] using q8 hf v j k hd
    | cast i =>
      cases v using Fin.lastCases with
      | last =>
        have dh : Nat.dist (n+2) i.val + Nat.dist k.val j.val = 2 := by
          change Nat.dist i.val (n+2) + Nat.dist j.val k.val = 2 at hd
          rwa [Nat.dist_comm (n+2) i.val,Nat.dist_comm k.val j.val]
        simpa [q6] using (q8 hf i k j dh).symm
      | cast v => simpa [q6] using hw (i,j) (v,k) hd

private noncomputable def q11 {n q : ℕ} : q3 (n+3) q ≃
    ((b : q3 (n+2) q) × {f : Fin 3 → Fin q // q7 b.val f}) where
  toFun b := by
    let w : q0 (n+2) → Fin q := fun (i,j) => b.val (i.castSucc,j)
    let f : Fin 3 → Fin q := fun j => b.val (Fin.last (n+2),j)
    have eq : q6 w f = b.val := by
      funext ⟨i,j⟩
      cases i using Fin.lastCases <;> simp [q6,w,f]
    have good := q10.mp (eq ▸ b.property)
    exact ⟨⟨w,good.1⟩,⟨f,good.2⟩⟩
  invFun := fun ⟨b,f⟩ => ⟨q6 b.val f.val,q10.mpr ⟨b.property,f.property⟩⟩
  left_inv b := by
    apply Subtype.ext
    funext ⟨i,j⟩
    cases i using Fin.lastCases <;> simp [q6]
  right_inv xx := by
    rcases xx with ⟨b,f⟩
    apply Sigma.ext
    · apply Subtype.ext
      funext ⟨i,j⟩
      simp [q6]
    · apply (Subtype.heq_iff_coe_eq (fun g => by simp [q7,q6])).mpr
      funext j
      simp [q6]

private def q12 {q : ℕ} (a b : Fin q) := (univ : Finset (Fin q)) \ {a,b}
private def q13 {q : ℕ} (a b c : Fin q) := (univ : Finset (Fin q)) \ {a,b,c}

private theorem q14 {q : ℕ} {a b : Fin q} (ab : a≠b) : (q12 a b).card = q-2 := by
  simp [q12,Finset.card_sdiff_of_subset,ab]

private theorem q15 {q : ℕ} {a b c : Fin q} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    (q13 a b c).card = q-3 := by simp [q13,Finset.card_sdiff_of_subset,ab,ac,bc]

private def q16 {q : ℕ} (p a b : Fin q) :=
  ((q12 p a) ×ˢ (q12 p b)).filter (fun x => x.1 ≠ x.2)

private theorem q17 {q : ℕ} {p a b : Fin q} (pa : p≠a) (pb : p≠b) (ab : a≠b) :
    (q16 p a b).card = (q-2)^2 - (q-3) := by
  let s := (q12 p a) ×ˢ (q12 p b)
  have diagonal : s.filter (fun x => ¬x.1≠x.2) = (q13 p a b).image (fun x => (x,x)) := by
    ext ⟨x,y⟩
    simp [s,q12,q13]
    aesop
  have h := s.card_filter_add_card_filter_not (fun x => x.1≠x.2)
  rw [diagonal,Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e),q15 pa pb ab] at h
  change (q16 p a b).card + (q-3) = (q12 p a ×ˢ q12 p b).card at h
  rw [Finset.card_product,q14 pa,q14 pb,←pow_two] at h
  omega

private def q18 {n q : ℕ} (w : q0 (n+2) → Fin q) :=
  q13 (w (q4 n,0)) (w (q4 n,2)) (w (q5 n,1)) ×ˢ
    q16 (w (q4 n,1)) (w (q5 n,0)) (w (q5 n,2))

private theorem q19 {n q : ℕ} (w : q0 (n+2) → Fin q) (f : Fin 3 → Fin q) :
    (f 1,f 0,f 2) ∈ q18 w ↔ q7 w f := by
  simp [q18,q16,q12,q13,q7]
  tauto

private def q20 {n q : ℕ} (w : q0 (n+2) → Fin q) :
    {f : Fin 3 → Fin q // q7 w f} ≃ ↥(q18 w) where
  toFun f := ⟨(f.val 1,f.val 0,f.val 2),(q19 w _).mpr f.property⟩
  invFun t := ⟨![t.val.2.1,t.val.1,t.val.2.2],(q19 w _).mp t.property⟩
  left_inv f := by apply Subtype.ext; funext j; fin_cases j <;> rfl
  right_inv t := by apply Subtype.ext; rfl

private theorem q21 {n q : ℕ} (w : q3 (n+2) q) :
    Nat.card {f : Fin 3 → Fin q // q7 w.val f} = (q-3)*((q-2)^2-(q-3)) := by
  rw [Nat.card_congr (q20 w.val),Nat.card_eq_fintype_card,Fintype.card_coe,q18,Finset.card_product,
      q15 (w.property _ _ ?_) (w.property _ _ ?_) (w.property _ _ ?_),
      q17 (w.property _ _ ?_) (w.property _ _ ?_) (w.property _ _ ?_)]
  all_goals simp [Nat.dist,q4,q5]

theorem q22 (n q : ℕ) (_hq : 3 ≤ q) : Nat.card (q3 (n+3) q) =
    Nat.card (q3 (n+2) q) * ((q-3)*((q-2)^2-(q-3))) := by
  classical
  rw [Nat.card_congr q11,Nat.card_sigma]
  simp_rw [q21]
  simp [Nat.card_eq_fintype_card]

end OMA.A222869

namespace OMA.A222869
open OMA.S_oeis_a222869

private def q23 {q : ℕ} (w : q3 1 q) : Fin 2 ↪ Fin q where
  toFun := ![w.val (0,0),w.val (0,2)]
  inj' := by
    intro i j e
    have neq := w.prop (0,0) (0,2) (by decide)
    fin_cases i <;> fin_cases j <;> first | rfl | exact (neq e).elim | exact (neq e.symm).elim

private def q24 (q : ℕ) : q3 1 q ≃ Fin q × (Fin 2 ↪ Fin q) where
  toFun w := (w.val (0,1),q23 w)
  invFun t := ⟨fun x => ![t.2 0,t.1,t.2 1] x.2,by
    rintro ⟨i,j⟩ ⟨k,l⟩ d e
    have ne : t.2 0 ≠ t.2 1 := fun eq => (by decide : (0:Fin 2)≠1) (t.2.injective eq)
    fin_cases i; fin_cases k; fin_cases j <;> fin_cases l <;>
      first | exact ne e | exact ne e.symm | contradiction⟩
  left_inv w := by
    apply Subtype.ext
    funext ⟨i,j⟩
    fin_cases i; fin_cases j <;> rfl
  right_inv t := by
    apply Prod.ext
    · rfl
    · apply DFunLike.ext
      intro i
      fin_cases i <;> rfl

private def q25 {n q : ℕ} (w : q3 (n+2) q) (i : Fin 2) : Fin 3 ↪ Fin q where
  toFun := ![w.val (i.castLE (by omega),0),w.val (i.castLE (by omega),2),
    w.val ((Fin.rev i).castLE (by omega),1)]
  inj' := by
    intro x y eq
    fin_cases i <;> fin_cases x <;> fin_cases y <;> first | rfl | (
      exfalso
      exact w.prop _ _ (by rfl) eq)

private def q26 (q : ℕ) : q3 2 q ≃ (Fin 3 ↪ Fin q) × (Fin 3 ↪ Fin q) where
  toFun w := (q25 (n:=0) w 0,q25 (n:=0) w 1)
  invFun t := ⟨fun x => ![![t.1 0,t.2 2,t.1 1], ![t.2 0,t.1 2,t.2 1]] x.1 x.2,by
    rintro ⟨i,j⟩ ⟨k,l⟩ d e
    have each (f : Fin 3 ↪ Fin q) {x y : Fin 3} (ne : x≠y) : f x≠f y := fun eq => ne (f.injective eq)
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      first | exact each t.1 (by decide) e | exact each t.2 (by decide) e | contradiction⟩
  left_inv w := by
    apply Subtype.ext
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> rfl
  right_inv t := by
    apply Prod.ext <;> apply DFunLike.ext <;> intro i <;> fin_cases i <;> rfl

theorem q27 (q : ℕ) : Nat.card (q3 1 q)=q^2*(q-1) := by
  classical
  rw [Nat.card_congr (q24 q),Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  simp [Nat.descFactorial_succ,pow_two]
  ring

theorem q28 (q : ℕ) : Nat.card (q3 2 q)=(q*(q-1)*(q-2))^2 := by
  classical
  rw [Nat.card_congr (q26 q),Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  simp [Nat.descFactorial_succ,pow_two]
  ring

theorem q29 (n q : ℕ) (hq : q<3) : Nat.card (q3 (n+2) q)=0 := by
  classical
  have : IsEmpty (q3 (n+2) q) := ⟨fun w => by
    have b := Fintype.card_le_of_injective _ (q25 w 0).injective
    simp only [Fintype.card_fin] at b
    omega⟩
  simp

end OMA.A222869

namespace OMA.A222869
open OMA.S_oeis_a222869 Finset

private def q30 {n : ℕ} (x : q0 n) : ℕ := 3*x.1.val+x.2.val

private theorem q31 {n : ℕ} : Function.Injective (@q30 n) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  change 3*i.val+j.val=3*k.val+l.val at eq
  have a := j.isLt
  have b := l.isLt
  have hi : i.val=k.val := by omega
  have hj : j.val=l.val := by omega
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

private abbrev q32 {n : ℕ} (w : q0 n → Fin 6) :=
  ∀ u c, c < w u → ∃ v, q30 v < q30 u ∧ w v = c

private theorem q33 {n : ℕ} {w g : q0 n → Fin 6} (nw : q32 w) (ng : q32 g)
    (same : ∀ x y, w x=w y ↔ g x=g y) : w=g := by
  have all (i : ℕ) : ∀ x, q30 x=i → w x=g x := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro x hx
      rcases lt_trichotomy (w x) (g x) with less|eq|less
      · obtain ⟨y,hy,eq⟩ := ng x (w x) less
        have q4 := ih (q30 y) (hy.trans_eq hx) y rfl
        have bad := (same y x).mp (q4.trans eq)
        exact (less.ne (eq.symm.trans bad)).elim
      · exact eq
      · obtain ⟨y,hy,eq⟩ := nw x (g x) less
        have q4 := ih (q30 y) (hy.trans_eq hx) y rfl
        have bad := (same y x).mpr (q4.symm.trans eq)
        exact (less.ne (eq.symm.trans bad)).elim
  exact funext (fun x => all _ x rfl)

private abbrev q34 {n q : ℕ} (w : q0 n → Fin q) := Set.range w

private theorem q35 {n q : ℕ} (w : q0 n → Fin q) (c : q34 w) :
    ∃ i : ℕ, ∃ x, q30 x=i ∧ w x=c.val := by
  obtain ⟨x,hx⟩ := c.property
  exact ⟨q30 x,x,rfl,hx⟩

private noncomputable def q36 {n q : ℕ} (w : q0 n → Fin q) (c : q34 w) : ℕ := by
  classical
  exact Nat.find (q35 w c)

private theorem q37 {n q : ℕ} (w : q0 n → Fin q) (c : q34 w) :
    ∃ x, q30 x=q36 w c ∧ w x=c.val := by
  classical
  exact Nat.find_spec (q35 w c)

private theorem q38 {n q : ℕ} (w : q0 n → Fin q) (x : q0 n) :
    q36 w ⟨w x,x,rfl⟩ ≤ q30 x := by
  classical
  exact Nat.find_min' (q35 w ⟨w x,x,rfl⟩) ⟨x,rfl,rfl⟩

private theorem q39 {n q : ℕ} (w : q0 n → Fin q) : Function.Injective (q36 w) := by
  intro c d h
  obtain ⟨x,hx,wx⟩ := q37 w c
  obtain ⟨y,hy,wy⟩ := q37 w d
  have eq := q31 (hx.trans (h.trans hy.symm))
  exact Subtype.ext (wx.symm.trans ((congrArg w eq).trans wy))

private theorem q40 {n q : ℕ} (hq : q≤6) (w : q0 n → Fin q) :
    ∃ g : q0 n → Fin 6, q32 g ∧ ∀ x y, g x=g y ↔ w x=w y := by
  classical
  let P : Finset ℕ := univ.image (q36 w)
  let root (c : q34 w) : P := ⟨q36 w c,mem_image.mpr ⟨c,mem_univ _,rfl⟩⟩
  let ord : Fin P.card ≃o P := P.orderIsoOfFin rfl
  let color (x : q0 n) : q34 w := ⟨w x,x,rfl⟩
  have pc : P.card≤6 := calc
    P.card ≤ (univ : Finset (q34 w)).card := card_image_le
    _ ≤ q := by simpa using Fintype.card_le_of_injective (fun c : q34 w => c.val) Subtype.val_injective
    _ ≤ 6 := hq
  let g (x : q0 n) := (ord.symm (root (color x))).castLE pc
  refine ⟨g,?_,?_⟩
  · intro x c hc
    have less : c.val < (ord.symm (root (color x))).val := hc
    let i : Fin P.card := ⟨c.val,less.trans (ord.symm (root (color x))).isLt⟩
    have lt := ord.strictMono (show i < ord.symm (root (color x)) from less)
    rw [ord.apply_symm_apply] at lt
    obtain ⟨d,_,hd⟩ := mem_image.mp (ord i).property
    obtain ⟨y,hy,wy⟩ := q37 w d
    have r : root d = ord i := Subtype.ext hd
    have cy : color y = d := Subtype.ext wy
    refine ⟨y,?_,?_⟩
    · exact hy ▸ (hd ▸ lt : q36 w d < q36 w (color x)) |>.trans_le (q38 w x)
    · apply Fin.ext
      change (ord.symm (root (color y))).val=c.val
      rw [cy,r,ord.symm_apply_apply]
  · intro x y
    constructor
    · intro h
      have hv := congrArg (fun v : Fin 6 => v.val) h
      have eq : ord.symm (root (color x))=ord.symm (root (color y)) := Fin.ext hv
      have er := congrArg Subtype.val (ord.symm.injective eq)
      exact congrArg Subtype.val (q39 w er)
    · intro h
      have ce : color x=color y := Subtype.ext h
      simp only [g,ce]

private abbrev q41 (n : ℕ) := {g : q0 n → Fin 6 // q2 g}

private def q42 {n q : ℕ} (u : (p : q41 n) × (q34 p.val ↪ Fin q)) : q3 n q :=
  ⟨fun x => u.2 ⟨u.1.val x,x,rfl⟩,fun x y hxy eq =>
    u.1.prop.1 x y hxy (congrArg Subtype.val (u.2.injective eq))⟩

private theorem q43 (n q : ℕ) : Function.Injective (@q42 n q) := by
  rintro ⟨p,e⟩ ⟨r,f⟩ he
  have atx (x : q0 n) : e ⟨p.val x,x,rfl⟩=f ⟨r.val x,x,rfl⟩ :=
    congrFun (congrArg Subtype.val he) x
  have same (x y : q0 n) : p.val x=p.val y ↔ r.val x=r.val y := by
    constructor
    · intro h
      exact congrArg Subtype.val (f.injective ((atx x).symm.trans
        ((congrArg e (Subtype.ext h)).trans (atx y))))
    · intro h
      exact congrArg Subtype.val (e.injective ((atx x).trans
        ((congrArg f (Subtype.ext h)).trans (atx y).symm)))
  have pr : p=r := Subtype.ext (q33 p.prop.2 r.prop.2 same)
  subst r
  have ef : e=f := by
    apply DFunLike.ext
    intro c
    obtain ⟨x,hx⟩ := c.prop
    have eq : (⟨p.val x,x,rfl⟩ : q34 p.val)=c := Subtype.ext hx
    exact eq ▸ atx x
  simp [ef]

private theorem q44 (n q : ℕ) (hq : q≤6) : Function.Surjective (@q42 n q) := by
  classical
  rintro ⟨w,proper⟩
  obtain ⟨g,ng,same⟩ := q40 hq w
  let p : q41 n := ⟨g,fun x y dist eq => proper x y dist ((same x y).mp eq),ng⟩
  let chooseX (c : q34 g) : q0 n := Classical.choose c.prop
  have chosen (c : q34 g) : g (chooseX c)=c.val := Classical.choose_spec c.prop
  let e : q34 g ↪ Fin q := ⟨fun c => w (chooseX c),by
    intro c d eq
    exact Subtype.ext ((chosen c).symm.trans (((same _ _).mpr eq).trans (chosen d)))⟩
  refine ⟨⟨p,e⟩,Subtype.ext (funext (fun x => ?_))⟩
  exact (same _ _).mp (chosen ⟨g x,x,rfl⟩)

private def q45 (n : ℕ) :
    q41 n ≃ {f : Fin n → Fin 3 → Fin 6 // Cond f ∧ RowMajorNew f} where
  toFun p := ⟨fun i j => p.val (i,j), by
    refine ⟨fun i i' j j' hd => p.prop.1 (i,j) (i',j') hd, ?_⟩
    intro i j c hc
    obtain ⟨⟨i',j'⟩,hlt,hc'⟩ := p.prop.2 (i,j) c hc
    refine ⟨i',j',?_,hc'⟩
    have hj := j.isLt
    have hj' := j'.isLt
    simp only [Fin.lt_def, ← Fin.val_inj]
    change 3 * i'.val + j'.val < 3 * i.val + j.val at hlt
    omega⟩
  invFun p := ⟨fun x => p.val x.1 x.2, by
    refine ⟨fun u v hd => p.prop.1 u.1 v.1 u.2 v.2 hd, ?_⟩
    intro u c hc
    obtain ⟨i',j',hlt,hc'⟩ := p.prop.2 u.1 u.2 c hc
    refine ⟨(i',j'),?_,hc'⟩
    have hj := u.2.isLt
    have hj' := j'.isLt
    simp only [Fin.lt_def, ← Fin.val_inj] at hlt
    change 3 * i'.val + j'.val < 3 * u.1.val + u.2.val
    omega⟩
  left_inv p := Subtype.ext (funext fun ⟨_,_⟩ => rfl)
  right_inv p := Subtype.ext rfl

theorem q46 (n : ℕ) : ∃ c : ℕ → ℕ,
    a n = ∑ k ∈ range 7, c k ∧
    ∀ q : ℕ, q≤6 → Nat.card (q3 n q) = ∑ k ∈ range 7, c k * q.descFactorial k := by
  classical
  let k (p : q41 n) := Fintype.card (q34 p.val)
  let c (j : ℕ) := (univ.filter (fun p : q41 n => k p=j)).card
  have inrange (p : q41 n) (_ : p∈univ) : k p∈range 7 := by
    have h := Fintype.card_le_of_injective (fun c : q34 p.val => c.val) Subtype.val_injective
    rw [Fintype.card_fin] at h
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  refine ⟨c,?_,?_⟩
  · have id := sum_fiberwise_of_maps_to inrange (fun _ : q41 n => (1:ℕ))
    have ha : a n = Nat.card (q41 n) := by
      rw [Nat.card_congr (q45 n), Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    simpa [ha,c,Nat.card_eq_fintype_card] using id.symm
  · intro q hq
    let equiv := Equiv.ofBijective (@q42 n q) ⟨q43 n q,q44 n q hq⟩
    rw [← Nat.card_congr equiv,Nat.card_sigma]
    simp_rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin]
    rw [← sum_fiberwise_of_maps_to inrange (fun p => q.descFactorial (k p))]
    apply sum_congr rfl
    intro j hj
    exact sum_const_nat (fun p hp => congrArg q.descFactorial (mem_filter.mp hp).2)

end OMA.A222869

namespace OMA.A222869
open OMA.S_oeis_a222869 Finset PowerSeries

def q47 (f : ℕ → ℕ) : ℕ :=
  265 * f 0 + 264 * f 1 + 135 * f 2 + 40 * f 3 + 15 * f 4 + f 6

theorem q48 (n : ℕ) : 720 * a n = q47 (fun q => Nat.card (q3 n q)) := by
  obtain ⟨c, hc, hf⟩ := q46 n
  rw [hc, q47, hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide),
    hf 4 (by decide), hf 6 (by decide)]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [Nat.descFactorial]
  ring

theorem q49 : a 1 = 3 := by
  have h := q48 1
  norm_num [q47, q27] at h
  omega

theorem q50 : a 2 = 34 := by
  have h := q48 2
  norm_num [q47, q28] at h
  omega

theorem q51 (t : ℕ) : a (t + 3) = 36 * 3 ^ t + 780 * 39 ^ t := by
  have power (q) (hq : 3 ≤ q) (u : ℕ) : Nat.card (q3 (u+2) q) =
      (q*(q-1)*(q-2))^2 * ((q-3)*((q-2)^2-(q-3)))^u := by
    induction u with
    | zero => simpa using q28 q
    | succ u ih => rw [show u+1+2=u+3 by omega, q22 u q hq, ih, pow_succ]; ring
  have h := q48 (t + 3)
  simp only [q47] at h
  rw [q29 (t+1) 0 (by decide), q29 (t+1) 1 (by decide),
    q29 (t+1) 2 (by decide), power 3 (by decide) (t+1),
    power 4 (by decide) (t+1), power 6 (by decide) (t+1)] at h
  norm_num [pow_succ] at h
  omega

theorem q52 : a 3 = 816 := by simpa using q51 0

theorem q53 : a 4 = 30528 := by simpa using q51 1

theorem q54 (n : ℕ) : a (n + 5) + 117 * a (n + 3) = 42 * a (n + 4) := by
  rw [show n+5=n+2+3 by omega, q51, q51, show n+4=n+1+3 by omega, q51]
  simp only [pow_succ]
  ring

/-- Barker's g.f.: Sum_{n >= 1} a(n) x^n = x(3 - 92x - 261x^2 + 234x^3) / ((1 - 3x)(1 - 39x)). -/
theorem q55 : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((1 - 3 * X) * (1 - 39 * X)) = X * (3 - 92 * X - 261 * X ^ 2 + 234 * X ^ 3) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * ((1 - 3 * X) * (1 - 39 * X)) = A - A * X ^ 1 * C 42 + A * X ^ 2 * C 117 := by
    rw [show (C (42 : ℚ) : ℚ⟦X⟧) = 42 from map_ofNat C 42,
      show (C (117 : ℚ) : ℚ⟦X⟧) = 117 from map_ofNat C 117]
    ring
  have e2 : (X * (3 - 92 * X - 261 * X ^ 2 + 234 * X ^ 3) : ℚ⟦X⟧) = X ^ 1 * C 3 - X ^ 2 * C 92 - X ^ 3 * C 261 + X ^ 4 * C 234 := by
    rw [show (C (3 : ℚ) : ℚ⟦X⟧) = 3 from map_ofNat C 3,
      show (C (92 : ℚ) : ℚ⟦X⟧) = 92 from map_ofNat C 92,
      show (C (234 : ℚ) : ℚ⟦X⟧) = 234 from map_ofNat C 234,
      show (C (261 : ℚ) : ℚ⟦X⟧) = 261 from map_ofNat C 261]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | n
  · simp
  · simp [q49]
  · norm_num [q49, q50]
  · norm_num [q49, q50, q52]
  · norm_num [q50, q52, q53]
  · have h := q54 n
    
    have hq : (a (n + 5) : ℚ) + 117 * (a (n + 3) : ℚ) = 42 * (a (n + 4) : ℚ) := by exact_mod_cast h
    simp only [show ¬ (n + 5 = 0) by omega,
      if_false,
      if_true,
      show 1 ≤ n + 5 by omega,
      show n + 5 - 1 = n + 4 by omega,
      show ¬ (n + 4 = 0) by omega,
      show 2 ≤ n + 5 by omega,
      show n + 5 - 2 = n + 3 by omega,
      show ¬ (n + 3 = 0) by omega,
      show ¬ (n + 5 = 1) by omega,
      show ¬ (n + 5 = 2) by omega,
      show ¬ (n + 5 = 3) by omega,
      show ¬ (n + 5 = 4) by omega]
    linear_combination hq

theorem q56 (n : ℕ) (hn : 2 < n) : a n = 4*3^(n-1) + 20*39^(n-2) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n-3, by omega⟩
  rw [q51, show t+3-1=t+2 by omega, show t+3-2=t+1 by omega]
  simp only [pow_succ]
  ring

end OMA.A222869

theorem N5Wrap_oeis_a222869.rootMain : type_of% @OMA.S_oeis_a222869.main :=
  ⟨OMA.A222869.q55, OMA.A222869.q56⟩

theorem OMA.solution : OMA.R_oeis_a222869_R1.H2 := N5Wrap_oeis_a222869.rootMain.2
