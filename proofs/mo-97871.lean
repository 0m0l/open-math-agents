import OMAStatements.S_mo_97871
open OMA.S_mo_97871
open scoped Pointwise ComplexConjugate
namespace OMA_Helpers
noncomputable section
open Complex MeasureTheory
def D (x y : ℂ) : ℝ := x.re*y.im-x.im*y.re
def N (x : ℂ) : ℝ := normSq x
lemma mulD (z x y : ℂ) : D (z*x) (z*y) = N z * D x y := by
  simp [D,N,normSq_apply]; ring
lemma combD (x y : ℂ) (a b c d : ℤ) :
    D (a*x+b*y) (c*x+d*y) = ((a*d-b*c : ℤ):ℝ)*D x y := by
  simp [D]; ring

variable (A B : Lattice) [DiscreteTopology A] [IsZLattice ℝ A]
    [DiscreteTopology B] [IsZLattice ℝ B]
def bas : Module.Basis (Fin 2) ℤ A :=
  Module.finBasisOfFinrankEq ℤ A (by rw [ZLattice.rank ℝ, Complex.finrank_real_complex])
def X : ℂ := bas A 0
def Y : ℂ := bas A 1
def V : ℝ := |D (X A) (Y A)|
lemma coords (x : A) : (x:ℂ) = (bas A).repr x 0 * X A + (bas A).repr x 1 * Y A := by
  have h := congrArg (fun y : A => (y:ℂ)) ((bas A).sum_repr x)
  rw [Fin.sum_univ_two] at h
  simpa [Fin.sum_univ_two, X,Y, zsmul_eq_mul] using h.symm
def F : ℝ := volume.real (ZSpan.fundamentalDomain Complex.basisOneI)
lemma vol : ZLattice.covolume A = V A * F := by
  rw [ZLattice.covolume_eq_det_mul_measureReal A volume (bas A) Complex.basisOneI]
  simp [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply,
    Complex.coe_basisOneI_repr,V,D,X,Y,F,mul_comm]
lemma vp : 0 < V A := by
  have h := ZLattice.covolume_pos A volume
  rw [vol] at h
  exact lt_of_le_of_ne (abs_nonneg _) (by intro e; rw [← e,zero_mul] at h; exact lt_irrefl _ h)
lemma dn : D (X A) (Y A) ≠ 0 := abs_pos.mp (vp A)
lemma ratio : ZLattice.covolume A / ZLattice.covolume B = V A / V B := by
  rw [vol,vol,mul_div_mul_right _ _ (show F ≠ 0 from fun e => by
    have h := ZLattice.covolume_pos A volume
    rw [vol,e,mul_zero] at h
    exact lt_irrefl _ h)]
lemma hm {A B : Lattice} {z : ℂ} : z ∈ hom A B ↔ ∀ x ∈ A, z*x ∈ B := by
  change z • A ≤ B ↔ _
  constructor
  · exact fun h x hx => h ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x,hx,rfl⟩)
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact h y hy

def Igr (x : ℝ) : Prop := ∃ n : ℤ, x = n
lemma imem {x : ℝ} (h : Igr x) : Igr (-x) := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨-n, by simp⟩
lemma deti {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) : Igr (D x y / V A) := by
  rw [show x = _ from coords A ⟨x,hx⟩,show y = _ from coords A ⟨y,hy⟩,combD]
  unfold V
  rcases lt_or_gt_of_ne (dn A) with h|h
  · rw [abs_of_neg h,div_neg_eq_neg_div,mul_div_cancel_right₀ _ (dn A)]
    exact imem ⟨_,rfl⟩
  · rw [abs_of_pos h,mul_div_cancel_right₀ _ (dn A)]
    exact ⟨_,rfl⟩
lemma expand {x y z : ℂ} {a b : ℤ} (h : D x y ≠ 0)
    (ha : D z y / D x y = a) (hb : D x z / D x y = b) : z = a*x+b*y := by
  rw [div_eq_iff h] at ha hb
  apply Complex.ext <;> simp [D] at ha hb h ⊢
  · apply mul_right_cancel₀ h
    linear_combination x.re * ha + y.re * hb
  · apply mul_right_cancel₀ h
    linear_combination x.im * ha + y.im * hb
lemma dual (z : ℂ) (h : ∀ x ∈ A, Igr (D z x / V A)) : z ∈ A := by
  have H (x : ℂ) (hx : x ∈ A) : Igr (D z x / D (X A) (Y A)) := by
    have hh := h x hx
    unfold V at hh
    rcases lt_or_gt_of_ne (dn A) with e|e
    · rw [abs_of_neg e,div_neg_eq_neg_div] at hh
      simpa using imem hh
    · rwa [abs_of_pos e] at hh
  obtain ⟨a,ha⟩ := H (Y A) (bas A 1).property
  obtain ⟨b,hb⟩ := imem (H (X A) (bas A 0).property)
  rw [← neg_div,show -D z (X A) = D (X A) z by unfold D; ring] at hb
  rw [expand (dn A) ha hb, ← zsmul_eq_mul, ← zsmul_eq_mul]
  exact A.add_mem (A.smul_mem a (bas A 0).property) (A.smul_mem b (bas A 1).property)

variable {l : ℕ}
def S (l : ℕ) := Real.sqrt l / 2
def W (l : ℕ) : ℂ := (1 + Real.sqrt l * Complex.I)/2
lemma sp (p : l.Prime) : 0 < S l := by
  have := p.pos
  unfold S
  positivity
omit [DiscreteTopology A] [IsZLattice ℝ A] in
lemma wmem (hA : hom A A = cmOrder l) : W l ∈ hom A A := by
  rw [hA]
  exact ⟨0,1,by simp [W]⟩
lemma adj {u : ℂ} (hu : u ∈ hom A B) : ((V A / V B : ℝ):ℂ)*conj u ∈ hom B A := by
  apply hm.mpr
  intro b hb
  apply dual
  intro x hx
  convert deti B hb (hm.mp hu x hx) using 1
  simp [D]
  have ha := (vp A).ne'
  have hb' := (vp B).ne'
  field_simp
  ring
lemma integr (p : l.Prime) (hA : hom A A = cmOrder l)
    {u v : ℂ} (hu : u ∈ hom A B) (hv : v ∈ hom A B) :
    Igr (V A / V B * D u v / S l) := by
  have h : ((V A / V B : ℝ):ℂ)*conj u * v ∈ hom A A := by
    apply hm.mpr
    intro x hx
    rw [mul_assoc]
    exact hm.mp (adj A B hu) _ (hm.mp hv x hx)
  rw [hA] at h
  obtain ⟨a,b,e⟩ := h
  refine ⟨b,(div_eq_iff (sp p).ne').mpr ?_⟩
  have H := congrArg Complex.im e
  simp at H
  unfold S D
  linear_combination H
omit [DiscreteTopology B] [IsZLattice ℝ B] in
lemma prodmem (hA : hom A A = cmOrder l) (hB : hom B B = cmOrder l)
    {x b : ℂ} (hx : x ∈ A) (hb : b ∈ B) :
    ((S l / V A : ℝ):ℂ) * b * conj x ∈ hom A B := by
  apply hm.mpr
  intro y hy
  obtain ⟨a,ha⟩ := deti A hx (hm.mp (wmem A hA) _ hy)
  obtain ⟨c,hc⟩ := deti A hx hy
  have H : ((S l / V A : ℝ):ℂ) * b * conj x * y = ((a-c : ℤ) + (c:ℂ)*W l)*b := by
    rw [show ((a-c : ℤ):ℂ) = (a:ℂ)-c by simp]
    simp only [← Complex.ofReal_intCast a, ← Complex.ofReal_intCast c, ← ha, ← hc]
    apply Complex.ext <;> simp [W,S,D] <;> ring
  rw [H]
  apply hm.mp _ b hb
  rw [hB]
  exact ⟨a-c,c,rfl⟩

def H (A B : Lattice) : Submodule ℤ ℂ where
  carrier := hom A B
  zero_mem' := hm.mpr (by simp)
  add_mem' := fun {x y} hx hy => hm.mpr fun z hz => by
    rw [add_mul]; exact B.add_mem (hm.mp hx _ hz) (hm.mp hy _ hz)
  smul_mem' := fun n x hx => hm.mpr fun z hz => by
    rw [smul_mul_assoc]; exact B.smul_mem n (hm.mp hx _ hz)

lemma minR {α : Type} (P : α → Prop) (f : α → ℝ)
    (hi : ∀ a, P a → Igr (f a)) (hp : ∀ a, P a → 0 < f a)
    (he : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  have g (a) (ha : P a) : ∃ n : ℕ, f a = n := by
    obtain ⟨i,h⟩ := hi a ha
    have := hp a ha
    rw [h] at this
    exact ⟨i.toNat,by rw [h, ← Int.cast_natCast, Int.toNat_of_nonneg (le_of_lt (by exact_mod_cast this))]⟩
  have e : ∃ n : ℕ, ∃ a, P a ∧ f a = n := by
    obtain ⟨a,ha⟩ := he
    obtain ⟨n,h⟩ := g a ha
    exact ⟨n,a,ha,h⟩
  obtain ⟨a,ha,h⟩ := Nat.find_spec e
  refine ⟨a,ha,fun b hb => ?_⟩
  obtain ⟨n,hn⟩ := g b hb
  rw [h,hn]
  exact_mod_cast Nat.find_min' e ⟨b,hb,hn⟩

lemma quotientI (L : Lattice) (f : ℂ → ℝ) (v : ℂ) (hv : v ∈ L)
    (hf : ∀ x y : ℂ, ∀ n : ℤ, f (x-n*y) = f x - n*f y)
    (h : 0 < f v) (hmn : ∀ x ∈ L, 0 < f x → f v ≤ f x)
    (x : ℂ) (hx : x ∈ L) : Igr (f x / f v) := by
  let n := ⌊f x / f v⌋
  have ha : (n:ℝ)*f v ≤ f x := (le_div_iff₀ h).mp (Int.floor_le _)
  have hb : f x < (n+1:ℝ)*f v := (div_lt_iff₀ h).mp (Int.lt_floor_add_one _)
  refine ⟨n,(div_eq_iff h.ne').mpr (le_antisymm ?_ ha)⟩
  by_contra! hh
  have hh' : x-n*v ∈ L := by rw [← zsmul_eq_mul]; exact L.sub_mem hx (L.smul_mem n hv)
  have := hmn _ hh' (by rw [hf]; linarith)
  rw [hf] at this
  linarith

lemma np {x : ℂ} (h : x ≠ 0) : 0 < N x := Complex.normSq_pos.mpr h
lemma xn : X A ≠ 0 := by
  intro h
  exact dn A (by simp [h,D])
lemma wi (x : ℂ) : D x (W l*x) = S l * N x := by
  simp [D,W,S,N,normSq_apply]; ring
lemma genmem {L : Lattice} {x y : ℂ} (hx : x ∈ L) (hy : y ∈ L) (a b : ℤ) :
    (a:ℂ)*x+b*y ∈ L := by
  rw [← zsmul_eq_mul,← zsmul_eq_mul]
  exact L.add_mem (L.smul_mem _ hx) (L.smul_mem _ hy)
set_option maxHeartbeats 800000 in
lemma prim (p : l.Prime) (hA : hom A A = cmOrder l) (hB : hom B B = cmOrder l)
    (k : ℝ) (hk : 0 < k) (ki : Igr k)
    (hh : ∀ x ∈ H A B, ∀ y ∈ H A B, Igr (V A / V B * D x y / S l / k)) : k = 1 := by
  have ha := vp A
  have hb := vp B
  have hs := sp p
  have nn (b : ℂ) (hb' : b ∈ B) : Igr (S l / V B * N b / k) := by
    have e := hh _ (prodmem A B hA hB (x := X A) (bas A 0).property hb') _
      (prodmem A B hA hB (x := Y A) (bas A 1).property hb')
    rw [mulD,show D (conj (X A)) (conj (Y A)) = -D (X A) (Y A) by simp [D]; ring,
      show N (((S l / V A : ℝ):ℂ)*b) = (S l / V A)^2 * N b by simp [N,Complex.normSq_ofReal,sq,div_mul_div_comm]] at e
    rcases lt_or_gt_of_ne (dn A) with h|h
    · have he : -D (X A) (Y A) = V A := (abs_of_neg h).symm
      rw [he] at e
      convert e using 1
      field_simp
    · have he : D (X A) (Y A) = V A := (abs_of_pos h).symm
      rw [he] at e
      convert imem e using 1
      field_simp
  have h : ((2*S l/k:ℝ):ℂ)*Complex.I ∈ hom B B := by
    apply hm.mpr
    intro x hx
    apply dual
    intro y hy
    obtain ⟨a,ea⟩ := nn x hx
    obtain ⟨b,eb⟩ := nn y hy
    obtain ⟨c,ec⟩ := nn (x+y) (B.add_mem hx hy)
    refine ⟨a+b-c,?_⟩
    push_cast
    rw [← ea,← eb,← ec]
    simp [D,N,normSq_apply]; ring
  rw [hB] at h
  obtain ⟨a,b,e⟩ := h
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  simp at er ei
  have ee : 2*S l/k = -2*(a:ℝ)*S l := by
    unfold S at ei ⊢
    linear_combination ei - (Real.sqrt l)*er
  have hh' : 1 = -(a:ℝ)*k := by
    rw [div_eq_iff hk.ne'] at ee
    apply mul_right_cancel₀ hs.ne'
    linear_combination ee / 2
  obtain ⟨n,rfl⟩ := ki
  have hi : (1:ℤ) = -a*n := by exact_mod_cast hh'
  have hn : (0:ℤ) < n := by exact_mod_cast hk
  exact_mod_cast (show n = 1 from le_antisymm (Int.le_of_dvd (by decide : (0:ℤ)<1)
    ⟨-a, by rw [mul_comm]; exact hi⟩) hn)
set_option maxHeartbeats 800000 in
lemma deg (z : ℂ) (hz : z ∈ hom A B) :
    (degree A B z : ℝ) = V A / V B * N z := by
  by_cases h : z = 0
  · subst z
    have inf : Infinite B := Infinite.of_injective (fun n : ℤ => n • bas B 0) (by
      intro n m e
      have := congrArg (fun x : B => (x:ℂ)) e
      simp only [Submodule.coe_smul_of_tower, zsmul_eq_mul] at this
      exact_mod_cast mul_right_cancel₀ (xn B) this)
    have : Infinite B.toAddSubgroup := inf
    unfold degree
    rw [zero_smul,show (0 : Lattice).toAddSubgroup = ⊥ from rfl,
      AddSubgroup.relIndex_bot_left, Nat.card_eq_zero_of_infinite]
    simp [N]
  let f : A →ₗ[ℤ] ↥(z • A) :=
    { toFun := fun x => ⟨z*x.val, (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
          ⟨x.val,x.property,rfl⟩⟩
      map_add' := by intros; apply Subtype.ext; simp [mul_add]
      map_smul' := by intros; apply Subtype.ext; simp; ring }
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      exact Subtype.ext (mul_left_cancel₀ h (congrArg Subtype.val he))
    · intro x
      obtain ⟨y,hy,e⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp x.property
      exact ⟨⟨y,hy⟩,Subtype.ext e⟩
  let b := (bas A).map (LinearEquiv.ofBijective f bij)
  have sub : z • A ≤ B := hz
  let t (j : Fin 2) : B := ⟨(b j).val, sub (b j).property⟩
  have E : D (t 0) (t 1) = N z * D (X A) (Y A) := mulD z _ _
  rw [coords B (t 0),coords B (t 1),combD] at E
  have E' := congrArg abs E
  rw [abs_mul,abs_mul,abs_of_pos (np h)] at E'
  unfold degree
  rw [AddSubgroup.relIndex_eq_natAbs_det _ _ sub b (bas B)]
  change (((bas B).det t).natAbs : ℝ) = _
  rw [Module.Basis.det_apply,
    Matrix.det_fin_two, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [div_mul_eq_mul_div, eq_div_iff (vp B).ne',mul_comm (V A)]
  change |(((((bas B).repr (t 0) 0 * (bas B).repr (t 1) 1 -
    (bas B).repr (t 1) 0 * (bas B).repr (t 0) 1 : ℤ)) : ℝ))| * V B = _
  rw [mul_comm ((bas B).repr (t 1) 0)]
  exact E'
lemma rp : 0 < V A / V B := div_pos (vp A) (vp B)
lemma big (hn : ¬ ∃ z : ℂ, z ≠ 0 ∧ z • A = B)
    {z : ℂ} (hz : z ∈ H A B) (h : z ≠ 0) : 2 ≤ V A / V B * N z := by
  have ht := mul_pos (rp A B) (np h)
  rw [← deg A B z hz] at ht ⊢
  have h0 : 0 < degree A B z := by exact_mod_cast ht
  have h1 : degree A B z ≠ 1 := fun e => hn ⟨z,h,le_antisymm hz (AddSubgroup.relIndex_eq_one.mp e)⟩
  exact_mod_cast (show 2 ≤ degree A B z by omega)

lemma scaleone (p : l.Prime) (hA : hom A A = cmOrder l) (hB : hom B B = cmOrder l)
    {u v : ℂ} (hu : u ∈ H A B) (hv : v ∈ H A B) (hd : 0 < D u v)
    (hg : ∀ x ∈ H A B, ∃ a b : ℤ, x = a*u+b*v) :
    V A / V B * D u v = S l := by
  have hr := rp A B
  have hs := sp p
  have hp := div_pos (mul_pos hr hd) hs
  suffices V A / V B * D u v / S l = 1 from (div_eq_one_iff_eq hs.ne').mp this
  apply prim A B p hA hB _ hp (integr A B p hA hu hv)
  intro x hx y hy
  obtain ⟨a,b,rfl⟩ := hg x hx
  obtain ⟨c,d,rfl⟩ := hg y hy
  rw [combD]
  refine ⟨a*d-b*c,(div_eq_iff hp.ne').mpr ?_⟩
  ring

lemma notprin (p : l.Prime) (hA : hom A A = cmOrder l) (hB : hom B B = cmOrder l)
    (hn : ¬ ∃ z : ℂ, z ≠ 0 ∧ z • A = B) :
    ¬ ∃ z : ℂ, hom A B = z • cmOrder l := by
  rintro ⟨z,he⟩
  have gen : ∀ x ∈ H A B, ∃ a b : ℤ, x = a*z+b*(W l*z) := by
    intro x hx
    change x ∈ hom A B at hx
    rw [he] at hx
    obtain ⟨w,⟨a,b,rfl⟩,rfl⟩ := hx
    exact ⟨a,b,by simp [smul_eq_mul,W]; ring⟩
  have hz : z ∈ H A B := by
    change z ∈ hom A B
    rw [he]
    exact ⟨1,⟨1,0,by simp⟩,by simp⟩
  have hw : W l*z ∈ H A B := by
    apply hm.mpr
    intro x hx
    rw [mul_assoc]
    exact hm.mp (wmem B hB) _ (hm.mp hz x hx)
  have nz : z ≠ 0 := by
    intro h
    obtain ⟨a,b,e⟩ := gen _ (prodmem A B hA hB (x := X A) (b := X B)
      (bas A 0).property (bas B 0).property)
    simp [h,(sp p).ne',(vp A).ne',xn] at e
  have eq := scaleone A B p hA hB hz hw (by rw [wi]; exact mul_pos (sp p) (np nz)) gen
  rw [wi,mul_left_comm] at eq
  nlinarith [mul_le_mul_of_nonneg_left (big A B hn hz nz) (sp p).le,sp p]
lemma posL {x y : ℂ} (h : 0 < D x y) : x ≠ 0 ∧ y ≠ 0 := by
  constructor <;> intro e <;> simp [e,D] at h

lemma reduce (p : l.Prime) (hA : hom A A = cmOrder l) (hB : hom B B = cmOrder l) :
    ∃ u ∈ H A B, ∃ v ∈ H A B, 0 < D u v ∧
      (∀ x ∈ H A B, ∀ y ∈ H A B, 0 < D x y → D u v ≤ D x y) ∧
      (∀ x ∈ H A B, ∀ y ∈ H A B, D x y = D u v → N u + N v ≤ N x + N y) := by
  let P (t : ℂ × ℂ) := t.1 ∈ H A B ∧ t.2 ∈ H A B ∧ 0 < D t.1 t.2
  have he : ∃ t, P t := by
    let x := ((S l / V A : ℝ):ℂ) * X B * conj (X A)
    have hx : x ∈ H A B := prodmem A B hA hB (x := X A) (b := X B)
      (bas A 0).property (bas B 0).property
    refine ⟨(x,W l*x), hx, ?_, ?_⟩
    · apply hm.mpr
      intro y hy
      change W l*x*y ∈ B
      rw [mul_assoc]
      exact hm.mp (wmem B hB) _ (hm.mp hx _ hy)
    · change 0 < D x (W l*x)
      rw [wi]
      exact mul_pos (sp p) (np (by simp [x,(sp p).ne',(vp A).ne',xn]))
  have hr := rp A B
  have hs := sp p
  obtain ⟨t,ht,htm⟩ := minR P (fun t => V A / V B * D t.1 t.2 / S l)
    (fun _ h => integr A B p hA h.1 h.2.1)
    (fun _ h => div_pos (mul_pos hr h.2.2) hs) he
  let Q (s : ℂ × ℂ) := P s ∧ D s.1 s.2 = D t.1 t.2
  have hi (s) (h : Q s) : Igr (V A / V B * (N s.1 + N s.2)) := by
    rw [mul_add, ← deg A B _ h.1.1, ← deg A B _ h.1.2.1]
    exact ⟨(degree A B s.1 : ℤ) + degree A B s.2, by simp⟩
  obtain ⟨⟨u,v⟩,⟨⟨hu,hv,hd⟩,eq⟩,hmin⟩ := minR Q _ hi
    (fun _ h => mul_pos hr (add_pos (np (posL h.1.2.2).1) (np (posL h.1.2.2).2))) ⟨t,ht,rfl⟩
  change D u v = _ at eq
  refine ⟨u,hu,v,hv,hd,?_,?_⟩
  · intro x hx y hy hxy
    rw [eq]
    exact (mul_le_mul_iff_right₀ hr).mp ((div_le_div_iff_of_pos_right hs).mp
      (htm (x,y) ⟨hx,hy,hxy⟩))
  · intro x hx y hy hxy
    exact (mul_le_mul_iff_right₀ hr).mp (hmin (x,y)
      ⟨⟨hx,hy,hxy.symm ▸ hd⟩,hxy.trans eq⟩)

omit [DiscreteTopology A] [IsZLattice ℝ A] [DiscreteTopology B] [IsZLattice ℝ B] in
lemma generate {u v : ℂ} (hu : u ∈ H A B) (hv : v ∈ H A B) (hd : 0 < D u v)
    (hmn : ∀ x ∈ H A B, ∀ y ∈ H A B, 0 < D x y → D u v ≤ D x y) :
    ∀ x ∈ H A B, ∃ a b : ℤ, x = a*u+b*v := by
  intro x hx
  obtain ⟨a,ha⟩ := quotientI (H A B) (D · v) u hu
    (by intros; simp [D]; ring) hd (fun y hy => hmn y hy v hv) x hx
  obtain ⟨b,hb⟩ := quotientI (H A B) (D u) v hv
    (by intros; simp [D]; ring) hd (hmn u hu) x hx
  exact ⟨a,b,expand hd.ne' ha hb⟩
omit [DiscreteTopology A] [IsZLattice ℝ A] [DiscreteTopology B] [IsZLattice ℝ B] in
lemma bound {u v : ℂ} (hu : u ∈ H A B) (hv : v ∈ H A B)
    (h : ∀ x ∈ H A B, ∀ y ∈ H A B, D x y = D u v → N u + N v ≤ N x + N y) :
    3 * N u * N v ≤ 4 * (D u v)^2 := by
  let t := 2 * (u.re*v.re + u.im*v.im)
  have e1 := h _ ((H A B).add_mem hu hv) v hv (by simp [D]; ring)
  have e2 := h _ ((H A B).sub_mem hu hv) v hv (by simp [D]; ring)
  have e3 := h u hu _ ((H A B).add_mem hv hu) (by simp [D]; ring)
  have e4 := h u hu _ ((H A B).sub_mem hv hu) (by simp [D]; ring)
  rw [show N (u+v) = N u + N v + t by simp [N,t,normSq_apply]; ring] at e1
  rw [show N (u-v) = N u + N v - t by simp [N,t,normSq_apply]; ring] at e2
  rw [show N (v+u) = N u + N v + t by simp [N,t,normSq_apply]; ring] at e3
  rw [show N (v-u) = N u + N v - t by simp [N,t,normSq_apply]; ring] at e4
  have E : 4 * D u v ^ 2 = 4 * N u * N v - t^2 := by
    simp [N,D,t,normSq_apply]; ring
  rw [E]
  nlinarith only [mul_nonneg (show 0 ≤ N u + t by linarith) (show 0 ≤ N v - t by linarith),
    mul_nonneg (show 0 ≤ N u - t by linarith) (show 0 ≤ N v + t by linarith)]

lemma small (hn : ¬ ∃ z : ℂ, z ≠ 0 ∧ z • A = B)
    {u v : ℂ} (hu : u ∈ H A B) (hv : v ∈ H A B) (hd : 0 < D u v)
    (he : V A / V B * D u v = S l)
    (h : 3 * N u * N v ≤ 4 * (D u v)^2) :
    4 * degree A B u < l + 1 ∧ 4 * degree A B v < l + 1 := by
  have ha := big A B hn hu (posL hd).1
  have hb := big A B hn hv (posL hd).2
  have hh : 3 * (V A / V B * N u) * (V A / V B * N v) ≤ (l:ℝ) := by
    calc
      _ = (V A / V B)^2 * (3 * N u * N v) := by ring
      _ ≤ (V A / V B)^2 * (4 * D u v ^ 2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = 4 * (V A / V B * D u v)^2 := by ring
      _ = _ := by rw [he]; unfold S; nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) l)]
  rw [← deg A B _ hu, ← deg A B _ hv] at hh
  rw [← deg A B _ hu] at ha
  rw [← deg A B _ hv] at hb
  have ht : 3 * degree A B u * degree A B v ≤ l := by exact_mod_cast hh
  have hau : 2 ≤ degree A B u := by exact_mod_cast ha
  have hbv : 2 ≤ degree A B v := by exact_mod_cast hb
  constructor <;> nlinarith

def C (x : QAlg l) : Prop := ∃ a b c d : ℤ,
  x.re = a + c/2 ∧ x.imI = b + d/2 ∧ x.imJ = c/2 ∧ x.imK = d/2

set_option maxHeartbeats 1000000 in
lemma orderC (hl : l % 4 = 3) (q : QAlg l) (hq : q ∈ endOrder l) : C q := by
  have aux : ∀ x : QAlg l, C x → C (x*q) := by
    unfold endOrder at hq
    induction hq using Subring.closure_induction with
    | mem y hy =>
      intro x hx
      obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := hx
      rcases hy with rfl | hy
      · refine ⟨-b-d,a+c,d,-c,?_⟩
        simp [i,ha,hb,hc,hd]; (repeat' constructor) <;> ring
      · change y = (1 / 2 : ℚ) • (1 + frob l) at hy
        subst y
        let m : ℤ := (l / 4 : ℕ) + 1
        have em : (m:ℚ) = (l+1:ℚ)/4 := by
          have e : 4*m = (l:ℤ)+1 := by unfold m; omega
          apply (eq_div_iff (by norm_num : (4:ℚ) ≠ 0)).mpr
          rw [mul_comm]
          exact_mod_cast e
        refine ⟨-c*m,-d*m,a+c,b+d,?_⟩
        simp [frob,ha,hb,hc,hd,em]; (repeat' constructor) <;> ring
    | zero =>
      intro x _
      exact ⟨0,0,0,0,by simp⟩
    | one => intro x hx; simpa
    | add y z _ _ iy iz =>
      intro x hx
      rw [mul_add]
      obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := iy x hx
      obtain ⟨e,f,g,h,he,hf,hg,hh⟩ := iz x hx
      refine ⟨a+e,b+f,c+g,d+h,?_⟩
      simp [ha,hb,hc,hd,he,hf,hg,hh]; (repeat' constructor) <;> ring
    | neg y _ iy =>
      intro x hx
      rw [mul_neg]
      obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := iy x hx
      exact ⟨-a,-b,-c,-d,by simp [ha,hb,hc,hd]; (repeat' constructor) <;> ring⟩
    | mul y z _ _ iy iz =>
      intro x hx
      rw [← mul_assoc]
      exact iz _ (iy x hx)
  simpa using aux 1 ⟨1,0,0,0,by simp⟩
lemma low (p : l.Prime) (a c : ℤ) (hc : c ≠ 0) :
    (l:ℚ) + 1 ≤ (2*(a:ℚ)+c)^2 + l*(c:ℚ)^2 := by
  have hp := p.pos
  suffices (l:ℤ)+1 ≤ (2*a+c)^2 + (l:ℤ)*c^2 by exact_mod_cast this
  have hl : (1:ℤ) ≤ l := by exact_mod_cast hp
  by_cases h : 2*a+c = 0
  · have hs : 4 ≤ c^2 := by
      rcases (show c ≤ -2 ∨ 2 ≤ c by omega) with hh | hh <;> nlinarith
    nlinarith
  · have hs : 1 ≤ c^2 := by rcases lt_or_gt_of_ne hc with hh|hh <;> nlinarith
    have ht : 1 ≤ (2*a+c)^2 := by
      rcases lt_or_gt_of_ne h with hh|hh <;> nlinarith
    nlinarith

lemma quat (p : l.Prime) (hl : l % 4 = 3) (q : QAlg l) (hq : q ∈ endOrder l)
    (ht : 4 * (q * star q).re < (l:ℚ) + 1) :
    q ∈ Subring.closure ({i l} : Set (QAlg l)) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := orderC hl q hq
  have E : 4 * (q * star q).re =
      ((2*(a:ℚ)+c)^2 + l*(c:ℚ)^2) + ((2*(b:ℚ)+d)^2 + l*(d:ℚ)^2) := by
    simp [ha,hb,hc,hd]; ring
  rw [E] at ht
  have cz : c = 0 := by
    by_contra h
    exact (not_le.mpr ht) (le_add_of_le_of_nonneg (low p a c h) (by positivity))
  have dz : d = 0 := by
    by_contra h
    exact (not_le.mpr ht) (le_add_of_nonneg_of_le (by positivity) (low p b d h))
  subst c d
  let R := Subring.closure ({i l} : Set (QAlg l))
  have e : q = a • (1 : QAlg l) + b • i l := by
    apply QuaternionAlgebra.ext <;> simp [ha,hb,hc,hd,i]
  rw [e]
  exact R.add_mem (R.zsmul_mem R.one_mem a) (R.zsmul_mem (Subring.subset_closure (Set.mem_singleton _)) b)
end
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_97871.main := by
  intro l p hl
  refine ⟨?_, quat p hl⟩
  intro A B _ _ _ _ hA hB hn
  dsimp only
  rw [ratio]
  refine ⟨notprin A B p hA hB hn,deg A B,?_⟩
  obtain ⟨u,hu,v,hv,hd,hmin,hshort⟩ := reduce A B p hA hB
  have gen := generate A B hu hv hd hmin
  have he := scaleone A B p hA hB hu hv hd gen
  refine ⟨u,v,?_,?_,small A B hn hu hv hd he (bound A B hu hv hshort)⟩
  · apply Set.ext
    intro x
    refine ⟨gen x,?_⟩
    rintro ⟨a,b,rfl⟩
    exact genmem hu hv a b
  · change V A / V B * |D u v| = S l
    rwa [abs_of_pos hd]
