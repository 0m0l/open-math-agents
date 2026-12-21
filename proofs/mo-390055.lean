import OMAStatements.S_mo_390055

/-!
Positive Laurent coefficients for Somos-6.
Based on Carroll and Speyer, The Cube Recurrence, Theorems 1 and 6
(https://arxiv.org/abs/math/0403417). This finite formulation tests unique
extension of a boundary coloring. A parity bit replaces square roots of
coefficients. The final specialization argument clears their inverses.
-/

namespace OMA.S_mo_390055

-- Finite cube grove proof of positive Laurentness in nine variables.
noncomputable section
open MvPolynomial
abbrev NP := MvPolynomial (Fin 9) ℕ
def emb : NP →+* Fld := (algebraMap (MvPolynomial (Fin 9) ℚ) Fld).comp
  (MvPolynomial.map (Nat.castRingHom ℚ))

theorem emb_inj : Function.Injective emb :=
  (IsFractionRing.injective (MvPolynomial (Fin 9) ℚ) Fld).comp
    (MvPolynomial.map_injective _ (show Function.Injective (Nat.castRingHom ℚ) from
      fun _ _ h => Nat.cast_injective (R := ℚ) h))

theorem emb_X (i : Fin 9) : emb (X i) = var i := by simp [emb, var]

def ev (i : Fin 9) : NP →+* ℕ := MvPolynomial.eval (fun j => if i = j then 0 else 1)

theorem ev_X (i j : Fin 9) : ev i (X j) = if i = j then 0 else 1 := by simp [ev]

theorem nz_emb {i : Fin 9} {p : NP} (h : ev i p ≠ 0) : emb p ≠ 0 := by
  intro e
  rw [emb_inj (e.trans (map_zero emb).symm), map_zero] at h
  exact h rfl

theorem vn (i : Fin 9) : var i ≠ 0 := by
  rw [← emb_X]
  exact (map_ne_zero_iff emb emb_inj).mpr (X_ne_zero i)

def Reg (i : Fin 9) (z : Fld) : Prop :=
  ∃ p q : NP, ev i p ≠ 0 ∧ ev i q ≠ 0 ∧ z * emb q = emb p

theorem Reg.nz {i z} (h : Reg i z) : z ≠ 0 := by
  obtain ⟨p,q,hp,_,e⟩ := h
  intro hz
  exact nz_emb hp (by rw [← e,hz,zero_mul])

theorem Reg.variable {i j : Fin 9} (h : i ≠ j) : Reg i (var j) :=
  ⟨X j,1,by simp [ev_X,h],by simp,by simp [emb_X]⟩

theorem Reg.mul {i x y} (hx : Reg i x) (hy : Reg i y) : Reg i (x*y) := by
  obtain ⟨p,q,hp,hq,e⟩ := hx
  obtain ⟨r,s,hr,hs,f⟩ := hy
  refine ⟨p*r,q*s,by rw [map_mul]; exact mul_ne_zero hp hr,
    by rw [map_mul]; exact mul_ne_zero hq hs,?_⟩
  rw [map_mul,map_mul,← e,← f]
  ring

theorem Reg.div {i x y} (hx : Reg i x) (hy : Reg i y) : Reg i (x/y) := by
  rw [div_eq_mul_inv]
  have yn := hy.nz
  apply hx.mul
  · obtain ⟨p,q,hp,hq,e⟩ := hy
    exact ⟨q,p,hq,hp,by rw [← e,inv_mul_cancel_left₀ yn]⟩


theorem Reg.tri {i x y z} (hx : Reg i x) (hy : Reg i y) (hz : Reg i z) :
    Reg i (var 6*x + var 7*y + var 8*z) := by
  obtain ⟨p,q,hp,hq,e⟩ := hx
  obtain ⟨r,s,hr,hs,f⟩ := hy
  obtain ⟨u,v,hu,hv,g⟩ := hz
  refine ⟨X 6*p*s*v + X 7*r*q*v + X 8*u*q*s,q*s*v,?_,?_,?_⟩
  · by_cases h : i = 6
    · subst i
      simp [ev_X,hr,hq,hv]
    · simp [ev_X,h,hp,hs,hv]
  · simp [hq,hs,hv]
  · simp only [map_mul,map_add,emb_X,← e,← f,← g]
    ring

theorem regular (n : ℕ) (i : Fin 9) (hi : 6 ≤ i.val) : Reg i (somos n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => rw [somos]; exact Reg.variable (by omega)
    | m+6 =>
      rw [somos, mul_assoc, mul_assoc (var 7), pow_two]
      exact (((ih (m+5) (by omega)).mul (ih (m+1) (by omega))).tri
        ((ih (m+4) (by omega)).mul (ih (m+2) (by omega)))
        ((ih (m+3) (by omega)).mul (ih (m+3) (by omega)))).div (ih m (by omega))

theorem sn (n : ℕ) : somos n ≠ 0 := (regular n 6 (by decide)).nz

theorem ev_dvd (i : Fin 9) (p : NP) (h : ev i p = 0) : X i ∣ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [ev] at h
    simp [h]
  | add p q ih jh =>
    rw [map_add,Nat.add_eq_zero_iff] at h
    exact dvd_add (ih h.1) (jh h.2)
  | mul_X p j ih =>
    by_cases hij : i = j
    · subst j; exact dvd_mul_left _ _
    · simp [ev_X,hij] at h
      exact dvd_mul_of_dvd_left (ih h) _

def Pol (x : Fld) : Prop := ∃ p, x = emb p
def den : NP := ∏ i : Fin 9, X i
def init : NP := ∏ i : Fin 6, X (Fin.castLE (by norm_num) i : Fin 9)
def L (x : Fld) : Prop := ∃ k : ℕ, Pol (x * emb den ^ k)

theorem Pol.mul {x y} (hx : Pol x) (hy : Pol y) : Pol (x*y) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  exact ⟨p*q,(map_mul ..).symm⟩

theorem Pol.add {x y} (hx : Pol x) (hy : Pol y) : Pol (x+y) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  exact ⟨p+q,(map_add ..).symm⟩

theorem Pol.l {x} (h : Pol x) : L x := ⟨0,by simpa using h⟩

theorem L.mul {x y} (hx : L x) (hy : L y) : L (x*y) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨k+j,by rw [pow_add,mul_mul_mul_comm]; exact hk.mul hj⟩

theorem L.add {x y} (hx : L x) (hy : L y) : L (x+y) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have hd (t : ℕ) : Pol (emb den ^ t) := ⟨den^t,(map_pow ..).symm⟩
  refine ⟨k+j,?_⟩
  rw [add_mul,pow_add,← mul_assoc,mul_comm (emb den ^ k),← mul_assoc]
  exact (hk.mul (hd j)).add (hj.mul (hd k))

theorem L.one : L 1 := Pol.l ⟨1,(map_one _).symm⟩
theorem L.zero : L 0 := Pol.l ⟨0,(map_zero _).symm⟩
theorem L.v (i) : L (var i) := Pol.l ⟨X i,(emb_X _).symm⟩
theorem L.iv (i) : L (var i)⁻¹ := by
  obtain ⟨q,hq⟩ : (X i : NP) ∣ den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  exact ⟨1,q,by rw [pow_one,hq,map_mul,emb_X,inv_mul_cancel_left₀ (vn _)]⟩

theorem strip {i : Fin 9} {x} (hx : Reg i x) {m : NP}
    (h : Pol (x * emb (m * X i))) : Pol (x * emb m) := by
  obtain ⟨p,q,hp,hq,e⟩ := hx
  obtain ⟨r,hr⟩ := h
  have h0 : r*q = p*(m*X i) := by
    apply emb_inj
    rw [map_mul,map_mul,← hr,← e]
    ring
  have h1 := congrArg (ev i) h0
  simp [ev_X,hq] at h1
  obtain ⟨t,ht⟩ := ev_dvd i r h1
  refine ⟨t,mul_right_cancel₀ (vn i) ?_⟩
  rw [map_mul,emb_X,← mul_assoc,ht,map_mul,emb_X,mul_comm (var i)] at hr
  exact hr

theorem den_eq : den = init * (X 6 * X 7 * X 8) := by
  simp [den, init, Fin.prod_univ_succ]
  ring

theorem finish (n) (h : L (somos n)) : ∃ (P : NP) (d : Fin 6 → ℕ),
    somos n * ∏ i : Fin 6, var (Fin.castLE (by norm_num) i) ^ d i = emb P := by
  obtain ⟨k,hk⟩ := h
  rw [← map_pow,den_eq,mul_pow] at hk
  have aux (j : ℕ) (hj : Pol (somos n * emb (init^k * (X 6 * X 7 * X 8)^j))) :
      Pol (somos n * emb (init^k)) := by
    induction j with
    | zero => simpa using hj
    | succ j ih =>
      rw [pow_succ,← mul_assoc,← mul_assoc,← mul_assoc] at hj
      exact ih (strip (regular n 6 (by decide)) (strip (regular n 7 (by decide))
        (strip (regular n 8 (by decide)) hj)))
  obtain ⟨p,e⟩ := aux k hk
  refine ⟨p,fun _ => k,?_⟩
  simpa [init, map_prod, emb_X, Finset.prod_pow] using e

-- Lattice geometry and boundary data.
abbrev Pt := ℕ × ℕ × ℕ
abbrev Ax := Fin 3
abbrev Face := Pt × Ax
def aa (p : Pt) : Pt := (p.1+1,p.2.1,p.2.2)
def bb (p : Pt) : Pt := (p.1,p.2.1+1,p.2.2)
def cc (p : Pt) : Pt := (p.1,p.2.1,p.2.2+1)
def up (p : Pt) : Pt := (p.1+1,p.2.1+1,p.2.2+1)
def step : Ax → Pt → Pt := ![aa, bb, cc]
def left : Ax → Pt → Pt := ![bb, cc, aa]
def right : Ax → Pt → Pt := ![cc, aa, bb]
def other (i : Ax) (p : Pt) := left i (right i p)
def wt (p : Pt) := p.1 + 2*p.2.1 + 3*p.2.2
def rk (p : Pt) := p.1 + p.2.1 + p.2.2
def Box (n : ℕ) (p : Pt) := p.1 ≤ n ∧ p.2.1 ≤ n ∧ p.2.2 ≤ n
def box (n : ℕ) := Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)

theorem mem_box {p n} : p ∈ box n ↔ Box n p := by
  simp [Box,box]

def level (n : ℕ) (p : Pt) : Fld := if wt p ≤ n then somos (n-wt p) else 1
theorem lnz (n p) : level n p ≠ 0 := by
  unfold level
  split
  · exact sn _
  · exact one_ne_zero

theorem startL {m : ℕ} (h : m < 6) : L (somos m) ∧ L (somos m)⁻¹ := by
  interval_cases m <;> rw [somos] <;> exact ⟨L.v _,L.iv _⟩

theorem endL {n p} (hp : n < wt p + 6) : L (level n p) ∧ L (level n p)⁻¹ := by
  unfold level
  split
  · exact startL (by omega)
  · exact ⟨L.one,by simpa using L.one⟩

theorem cube_eq {n p} (hp : wt p + 6 ≤ n) :
    level n p * level n (up p) =
    var 6 * level n (aa p) * level n (bb (cc p)) +
    var 7 * level n (bb p) * level n (cc (aa p)) +
    var 8 * level n (cc p) * level n (aa (bb p)) := by
  let m := n - wt p - 6
  have e : somos (m+6) * somos m = _ := (congrArg (· * somos m) (somos.eq_7 m)).trans
    (div_mul_cancel₀ _ (sn m))
  have aux (r : Pt) (k : ℕ) (hr : wt r + k = wt p + 6) :
      level n r = somos (m+k) := by
    rw [level,if_pos (by omega)]
    congr 1
    omega
  rw [aux p 6 rfl,aux (up p) 0 (by simp [wt,up]; omega),
    aux (aa p) 5 (by simp [wt,aa]; omega),aux (bb (cc p)) 1 (by simp [wt,bb,cc]; omega),
    aux (bb p) 4 (by simp [wt,bb]; omega),aux (cc (aa p)) 2 (by simp [wt,cc,aa]; omega),
    aux (cc p) 3 (by simp [wt,cc]; omega),aux (aa (bb p)) 3 (by simp [wt,aa,bb]; omega)]
  rw [pow_two,← mul_assoc] at e
  exact e

def AtSurf (n : ℕ) (U : Finset Pt) (s : Pt → Pt) (p : Pt) : Prop :=
  Box n p ∧ p ∉ U ∧ ∀ t, s t = p → t ∈ U
def fs (n : ℕ) (U : Finset Pt) : Finset Face := by
  classical
  exact ((box n) ×ˢ (Finset.univ : Finset Ax)).filter fun f => AtSurf n U (step f.2) f.1

theorem mem_fs {n U p i} : (p,i) ∈ fs n U ↔ AtSurf n U (step i) p := by
  classical
  simp [fs,mem_box]
  exact fun h => h.1

def ideal (n : ℕ) (U : Finset Pt) : Prop :=
  (∀ p ∈ U, wt p + 6 ≤ n) ∧ ∀ p ∈ U, ∀ t, t ≤ p → t ∈ U

structure Move (n : ℕ) (U : Finset Pt) (p : Pt) : Prop where
  hp : wt p + 6 ≤ n
  out : p ∉ U
  below : ∀ t, t ≤ p → t ≠ p → t ∈ U
  above : ∀ t, p ≤ t → t ∉ U

theorem Move.swap {n U p} (m : Move n U p) {s : Pt → Pt}
    (hs : ∀ t, t < s t) (inj : Function.Injective s) (hb : Box n (s p)) (r : Pt) :
    AtSurf n (insert p U) s r ↔ r = s p ∨ (AtSurf n U s r ∧ r ≠ p) := by
  have h := hs p
  unfold AtSurf
  simp only [Finset.mem_insert,not_or]
  constructor
  · rintro ⟨a,⟨b,c⟩,d⟩
    by_cases e : r = s p
    · exact .inl e
    exact .inr ⟨⟨a,c,fun t ht => (d t ht).resolve_left (fun eq => e (ht.symm.trans (congrArg s eq)))⟩,b⟩
  · rintro (rfl | ⟨⟨a,b,c⟩,d⟩)
    · exact ⟨hb,⟨ne_of_gt h,m.above _ h.le⟩,fun t ht => .inl (inj ht)⟩
    · exact ⟨a,⟨d,b⟩,fun t ht => .inr (c t ht)⟩

theorem up_inc (p : Pt) : p < up p := by
  apply lt_of_le_of_ne
  · exact ⟨Nat.le_succ _,Nat.le_succ _,Nat.le_succ _⟩
  · intro h; have := congrArg Prod.fst h; simp [up] at this
theorem step_inc (i : Ax) (p : Pt) : p < step i p := by
  rcases p with ⟨x,y,z⟩
  apply lt_of_le_of_ne
  · fin_cases i <;> simp [step,aa,bb,cc,Prod.mk_le_mk]
  · fin_cases i <;> simp [step,aa,bb,cc]

theorem up_inj : Function.Injective up := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩
  simp [up]
theorem step_inj (i : Ax) : Function.Injective (step i) := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩
  fin_cases i <;> simp [step,aa,bb,cc]

theorem Move.surf {n U p} (m : Move n U p) {s : Pt → Pt} (inc : ∀ t, t < s t) :
    AtSurf n U s p := by
  have h := m.hp
  unfold wt at h
  refine ⟨by unfold Box; omega,m.out,fun t ht => ?_⟩
  have e : t < p := ht ▸ inc t
  exact m.below t e.le e.ne

theorem Move.f0 {n U p} (m : Move n U p) (i) : (p,i) ∈ fs n U :=
  mem_fs.mpr (m.surf (step_inc i))

theorem Move.f1 {n U p} (m : Move n U p) (i r) :
    (r,i) ∈ fs n (insert p U) ↔ r = step i p ∨ ((r,i) ∈ fs n U ∧ r ≠ p) := by
  rw [mem_fs,mem_fs]
  apply m.swap (step_inc i) (step_inj i)
  have h := m.hp
  unfold wt at h
  fin_cases i <;> simp [Box,step,aa,bb,cc] <;> omega

theorem Move.v1 {n U p} (m : Move n U p) (r) :
    AtSurf n (insert p U) up r ↔ r = up p ∨ (AtSurf n U up r ∧ r ≠ p) := by
  apply m.swap up_inc up_inj
  have h := m.hp
  unfold wt at h
  simp [Box,up]; omega

theorem lower_other {p r : Pt} {i : Ax} (h : up p ≤ other i r) :
    ∃ t, p ≤ t ∧ step i t = r := by
  rcases p with ⟨a,b,c⟩
  rcases r with ⟨x,y,z⟩
  fin_cases i
  · refine ⟨(x-1,y,z),?_⟩
    simp [up,other,left,right,step,aa,bb,cc,Prod.mk_le_mk] at *
    omega
  · refine ⟨(x,y-1,z),?_⟩
    simp [up,other,left,right,step,aa,bb,cc,Prod.mk_le_mk] at *
    omega
  · refine ⟨(x,y,z-1),?_⟩
    simp [up,other,left,right,step,aa,bb,cc,Prod.mk_le_mk] at *
    omega

theorem corners (i : Ax) (r : Pt) :
    r ≤ left i r ∧ r ≤ right i r ∧ left i r ≤ other i r ∧ right i r ≤ other i r := by
  rcases r with ⟨x,y,z⟩
  fin_cases i <;> simp [other,left,right,aa,bb,cc,Prod.mk_le_mk]

def Away (p t : Pt) := t ≠ p ∧ t ≠ up p
def rest (n U) (p : Pt) := (fs n U).filter fun f => f.1 ≠ p

theorem Move.avoid {n U p} (m : Move n U p) {r i} (h : (r,i) ∈ rest n U p)
    {t} (lo : r ≤ t) (hi : t ≤ other i r) : Away p t := by
  obtain ⟨hf,hne⟩ := Finset.mem_filter.mp h
  obtain ⟨_,hr,hpre⟩ := mem_fs.mp hf
  constructor
  · rintro rfl
    exact hr (m.below r lo hne)
  · intro e
    rw [e] at hi
    obtain ⟨u,hu,eu⟩ := lower_other hi
    exact m.above u hu (hpre u eu)

def triple (r : Ax → Pt) (S : Finset Face) :=
  insert (r 0,0) (insert (r 1,1) (insert (r 2,2) S))
theorem mem_triple (r S t i) : (t,i) ∈ triple r S ↔ t = r i ∨ (t,i) ∈ S := by
  fin_cases i <;> simp [triple]

theorem Move.old {n U p} (m : Move n U p) :
    fs n U = triple (fun _ => p) (rest n U p) := by
  ext ⟨t,i⟩
  rw [mem_triple,rest,Finset.mem_filter]
  by_cases e : t = p
  · subst t; simp [m.f0]
  · simp [e]

theorem Move.new {n U p} (m : Move n U p) :
    fs n (insert p U) = triple (fun i => step i p) (rest n U p) := by
  ext ⟨t,i⟩
  rw [mem_triple,rest,Finset.mem_filter,m.f1]

theorem Move.fresh {n U p} (m : Move n U p) (i) : (step i p,i) ∉ rest n U p := by
  intro h
  exact m.out ((mem_fs.mp (Finset.mem_filter.mp h).1).2.2 p rfl)

-- Unique extension of colors replaces a connectivity condition on infinite graphs.
abbrev Paint := Pt → Pt
abbrev Cond := Paint → Prop
def label (p : Pt) : Pt :=
  (p.1 - max p.2.1 p.2.2, p.2.1 - max p.1 p.2.2, p.2.2 - max p.1 p.2.1)

def freeOf (x : Pt) (P : Cond) : Prop :=
  ∀ c v, P (Function.update c x v) ↔ P c
def bindC (P : Cond) (x y : Pt) : Cond := fun c => P c ∧ c x = c y
def pin (P : Cond) (x : Pt) : Cond := fun c => P c ∧ c x = label x
def Z (P : Cond) : Fld := by
  classical
  exact if ∃! c, P c then 1 else 0

theorem freeOf.bind {x P a b} (h : freeOf x P) (ha : a ≠ x) (hb : b ≠ x) :
    freeOf x (bindC P a b) := by
  intro c v
  simp [bindC,h c v,ha,hb]
theorem freeOf.pin_free {x P y} (h : freeOf x P) (hy : y ≠ x) : freeOf x (pin P y) := by
  intro c v
  simp [pin,h c v,hy]

theorem replace_value {P : Cond} {x} (hp : freeOf x P)
    {a b : Paint → Pt} (ha : ∀ c v, a (Function.update c x v) = a c)
    (hb : ∀ c v, b (Function.update c x v) = b c)
    (h : ∃! c, P c ∧ c x = a c) : ∃! c, P c ∧ c x = b c := by
  obtain ⟨c,⟨hc,_⟩,hu⟩ := h
  refine ⟨Function.update c x (b c),⟨(hp _ _).mpr hc,by rw [hb,Function.update_self]⟩,?_⟩
  rintro d ⟨hd,ed⟩
  have e := hu (Function.update d x (a d)) ⟨(hp _ _).mpr hd,by rw [ha,Function.update_self]⟩
  rw [← e,hb,Function.update_idem,← ed,Function.update_eq_self]

theorem replace_pin {P : Cond} {x y} (h : freeOf x P) (hy : y ≠ x) :
    Z (bindC P x y) = Z (pin P x) := by
  classical
  have ha : ∀ (c : Paint) (v : Pt), (Function.update c x v) y = c y :=
    fun c v => Function.update_of_ne hy _ _
  have hb : ∀ (c : Paint) (v : Pt), (fun _ : Paint => label x) (Function.update c x v) =
      (fun _ : Paint => label x) c := fun _ _ => rfl
  have e : (∃! c, bindC P x y c) ↔ (∃! c, pin P x c) :=
    ⟨replace_value (a := fun c => c y) h ha hb,replace_value (b := fun c => c y) h hb ha⟩
  simp only [Z,e]

theorem isolated {x P} (h : freeOf x P) : Z P = 0 := by
  classical
  apply if_neg
  rintro ⟨c,hc,hu⟩
  have e := congrFun (hu (Function.update c x (up (c x))) ((h c _).mpr hc)) x
  rw [Function.update_self] at e
  exact (up_inc _).ne e.symm

def pins (n : ℕ) (U : Finset Pt) : Cond := fun c => ∀ t, ¬ AtSurf n U up t → c t = label t
def outside (n : ℕ) (U : Finset Pt) (p : Pt) : Cond := fun c => ∀ t, Away p t → ¬ AtSurf n U up t → c t = label t
theorem outside_free (n U p) : freeOf p (outside n U p) ∧ freeOf (up p) (outside n U p) := by
  constructor <;> intro c v <;> unfold outside <;> constructor <;> intro h t ht ht' <;>
    simpa [ht.1,ht.2] using h t ht ht'

theorem Move.old_pin {n U p} (m : Move n U p) : pins n U = pin (outside n U p) (up p) := by
  funext c
  apply propext
  constructor
  · intro h
    exact ⟨fun t _ ht => h t ht,h _ (fun e => m.out (e.2.2 p rfl))⟩
  · rintro ⟨h,hq⟩ t ht
    by_cases e : t = up p
    · exact e.symm ▸ hq
    exact h t ⟨fun et => ht (et.symm ▸ m.surf up_inc),e⟩ ht

theorem Move.new_pin {n U p} (m : Move n U p) :
    pins n (insert p U) = pin (outside n U p) p := by
  funext c
  apply propext
  constructor
  · intro h
    refine ⟨fun t ha ht => h t ?_,h _ (fun e => e.2.1 (Finset.mem_insert_self _ _))⟩
    rw [m.v1]
    exact fun e => ht ((e.resolve_left ha.2).1)
  · rintro ⟨h,hp⟩ t ht
    rw [m.v1,not_or] at ht
    by_cases e : t = p
    · exact e.symm ▸ hp
    exact h t ⟨e,ht.1⟩ (fun a => ht.2 ⟨a,e⟩)

-- Commuting face operators. The bit pays D for every second long diagonal.
abbrev Cont := Bool → Cond → Fld
def D := var 6 * var 7 * var 8
def charge (b : Bool) : Fld := if b then D else 1
def coeff (i : Ax) : Fld := ![var 6,var 7,var 8] i
def sw (n : ℕ) (f : Face) := level n f.1 * level n (other f.2 f.1)
def lw (n : ℕ) (f : Face) := level n (left f.2 f.1) * level n (right f.2 f.1)
def normF (n : ℕ) (f : Face) := if f.2 = 2 then lw n f else sw n f
def sh (n : ℕ) (f : Face) := sw n f / normF n f
def lg (n : ℕ) (f : Face) := lw n f / normF n f / coeff f.2
def short (f : Face) (P : Cond) := bindC P f.1 (other f.2 f.1)
def long (f : Face) (P : Cond) := bindC P (left f.2 f.1) (right f.2 f.1)
def op (n : ℕ) (f : Face) : Function.End Cont := fun k b P =>
  sh n f * k b (short f P) + lg n f * charge b * k (!b) (long f P)

theorem op_comm (n f g) : Commute (op n f) (op n g) := by
  have e (P : Cond) (x y u v : Pt) : bindC (bindC P x y) u v = bindC (bindC P u v) x y := by
    funext c; apply propext; simp only [bindC]; tauto
  show (op n f) ∘ (op n g) = (op n g) ∘ (op n f)
  funext k b P
  change op n f (op n g k) b P = op n g (op n f k) b P
  unfold op short long
  rw [e P f.1 _ g.1,e P (left f.2 f.1) _ g.1,
    e P f.1 _ (left g.2 g.1),e P (left f.2 f.1) _ (left g.2 g.1)]
  ring

theorem pair (n : ℕ) (S : Finset Face) :
    (↑S : Set Face).Pairwise (Function.onFun Commute (op n)) := fun _ _ _ _ _ => op_comm _ _ _
def ops (n : ℕ) (S : Finset Face) : Function.End Cont :=
  S.noncommProd (op n) (pair n S)
theorem ops_insert {n S f} (h : f ∉ S) (k b P) :
    ops n (insert f S) k b P =
      sh n f * ops n S k b (short f P) + lg n f * charge b * ops n S k (!b) (long f P) := by
  unfold ops
  rw [Finset.noncommProd_insert_of_notMem _ _ _ _ h]
  rfl
theorem ops_empty (n k b P) : ops n ∅ k b P = k b P := by
  unfold ops
  rw [Finset.noncommProd_empty]
  rfl

def term : Cont := fun _ P => Z P
def partition (n : ℕ) (U : Finset Pt) := ops n (fs n U) term false (pins n U)

theorem ops_triple (n) (r : Ax → Pt) (S : Finset Face) (h : ∀ i, (r i,i) ∉ S) :
    ops n (triple r S) = ops n S * ops n (triple r ∅) := by
  have e : triple r S = S ∪ triple r ∅ := by
    ext ⟨t,i⟩
    simp [mem_triple,or_comm]
  have d : Disjoint S (triple r ∅) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨t,i⟩ ht hi
    simp [mem_triple] at hi
    subst t
    exact h i ht
  rw [e]
  unfold ops
  rw [Finset.noncommProd_union_of_disjoint d]

-- The eight configurations, in binary order. The first and last bits specify
-- long edges on the first and third faces, respectively.
def eight (d : Bool) (s t r l m k z0 z1 z2 z3 z4 z5 z6 z7 : Fld) :=
  s * (t * (r*z0 + k*charge d*z1) + m*charge d * (r*z2 + k*charge (!d)*z3)) +
  l*charge d * (t * (r*z4 + k*charge (!d)*z5) +
    m*charge (!d) * (r*z6 + k*charge (!(!d))*z7))

theorem expand3 (n) (r : Ax → Pt) (b P) :
    ops n (triple r ∅) term b P =
    eight b (sh n (r 0,0)) (sh n (r 1,1)) (sh n (r 2,2))
      (lg n (r 0,0)) (lg n (r 1,1)) (lg n (r 2,2))
      (Z (short (r 2,2) (short (r 1,1) (short (r 0,0) P))))
      (Z (long (r 2,2) (short (r 1,1) (short (r 0,0) P))))
      (Z (short (r 2,2) (long (r 1,1) (short (r 0,0) P))))
      (Z (long (r 2,2) (long (r 1,1) (short (r 0,0) P))))
      (Z (short (r 2,2) (short (r 1,1) (long (r 0,0) P))))
      (Z (long (r 2,2) (short (r 1,1) (long (r 0,0) P))))
      (Z (short (r 2,2) (long (r 1,1) (long (r 0,0) P))))
      (Z (long (r 2,2) (long (r 1,1) (long (r 0,0) P)))) := by
  unfold triple
  simp only [ops_insert (show (r 0,(0:Ax)) ∉
      (insert (r 1,1) (insert (r 2,2) (∅ : Finset Face))) by simp),
    ops_insert (show (r 1,(1:Ax)) ∉ insert (r 2,2) (∅ : Finset Face) by simp),
    ops_insert (show (r 2,(2:Ax)) ∉ (∅ : Finset Face) by simp),ops_empty]
  rfl

theorem charge_pair (d) : charge d * charge (!d) = D := by
  cases d <;> simp [charge]

theorem regroup (d : Bool) (r l m k i j e f g : Fld) :
    eight d 1 1 r l m k i e f j g j j 0 =
      r*i + (D*(m*k+l*k+l*m*r))*j + charge d * (k*e+m*r*f+l*r*g) := by
  rw [← charge_pair d]
  unfold eight
  ring

set_option maxHeartbeats 800000 in
theorem flip_weight (x y a b c u v w : Fld) (hx : x ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (eq : x*y = var 6*a*u + var 7*b*v + var 8*c*w) :
    D * (c*a/(x*v)/var 7 * (1/var 8) + b*c/(x*u)/var 6 * (1/var 8) +
      b*c/(x*u)/var 6 * (c*a/(x*v)/var 7) * (x*w/(a*b))) = y*c/(u*v) := by
  unfold D
  have h6 := vn 6
  have h7 := vn 7
  have h8 := vn 8
  field_simp
  linear_combination -c * eq

theorem flip_single (x y a b c u v w t : Fld) (hx : x ≠ 0) (hy : y ≠ 0)
    (hb : b ≠ 0) (hv : v ≠ 0) :
    b*c/(x*u)/t * (x*w/(a*b)) = v*w/(y*a)/t * (y*c/(u*v)) := by
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
    _ = b*b⁻¹ * (x*x⁻¹) * (c*w*t⁻¹*u⁻¹*a⁻¹) := by ring
    _ = v*v⁻¹ * (y*y⁻¹) * (c*w*t⁻¹*u⁻¹*a⁻¹) := by
      rw [mul_inv_cancel₀ hb,mul_inv_cancel₀ hx,mul_inv_cancel₀ hv,mul_inv_cancel₀ hy]
    _ = _ := by ring

theorem flip_eight (d : Bool) (x y a b c u v w i j e f g : Fld)
    (hx : x ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (eq : x*y = var 6*a*u + var 7*b*v + var 8*c*w) :
    eight d 1 1 (x*w/(a*b)) (b*c/(x*u)/var 6) (c*a/(x*v)/var 7) (1/var 8)
      i e f j g j j 0 =
    eight d 1 1 (y*c/(u*v)) (v*w/(y*a)/var 6) (w*u/(y*b)/var 7) (1/var 8)
      j e f i g i i 0 := by
  have eq' : y*x = var 6*u*a + var 7*v*b + var 8*w*c := by rw [mul_comm y,eq]; ring
  have h := flip_single x y b a c v u w (var 7) hx hy ha hu
  rw [mul_comm a c,mul_comm b a,mul_comm u w,mul_comm v u] at h
  rw [regroup,regroup,flip_weight _ _ _ _ _ _ _ _ hx ha hb hu hv eq,
    flip_weight _ _ _ _ _ _ _ _ hy hu hv ha hb eq',h,
    flip_single _ _ _ _ _ _ _ _ (var 6) hx hy hb hv]
  ring

theorem link_rev (P x y) : bindC P x y = bindC P y x := by
  funext c
  exact propext (and_congr_right fun _ => eq_comm)

def links (P : Cond) (a b c d : Pt) := Z (bindC (bindC P a b) c d)
theorem links_swap (P a b c d) : links P a b c d = links P c d a b := by
  unfold links
  congr 1
  funext t
  apply propext
  simp only [bindC]; tauto

theorem collapse (d : Bool) (s t r l m k : Fld) (P : Cond) (x a b c u v w : Pt)
    (hp : freeOf x P) (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x)
    (hu : u ≠ x) (hv : v ≠ x) (hw : w ≠ x) :
    eight d s t r l m k
      (Z (bindC (bindC (bindC P x u) x v) x w))
      (Z (bindC (bindC (bindC P x u) x v) a b))
      (Z (bindC (bindC (bindC P x u) c a) x w))
      (Z (bindC (bindC (bindC P x u) c a) a b))
      (Z (bindC (bindC (bindC P b c) x v) x w))
      (Z (bindC (bindC (bindC P b c) x v) a b))
      (Z (bindC (bindC (bindC P b c) c a) x w))
      (Z (bindC (bindC (bindC P b c) c a) a b))
      = eight d s t r l m k
      (links (pin P x) u v v w)
      (links (pin P x) u v a b)
      (links (pin P x) w u c a)
      (links (pin P x) a b b c)
      (links (pin P x) v w b c)
      (links (pin P x) a b b c)
      (links (pin P x) a b b c)
      0
      := by
  congr 1
  · have he : (bindC (bindC (bindC P x u) x v) x w) = (bindC (bindC (bindC P u v) v w) x u) := by
      funext t0; apply propext; simp only [bindC]; grind
    rw [he,replace_pin ((hp.bind hu hv).bind hv hw) hu]
    unfold links
    congr 1
    funext t0; apply propext; simp only [pin,bindC]; tauto
  · have he : (bindC (bindC (bindC P x u) x v) a b) = (bindC (bindC (bindC P u v) a b) x u) := by
      funext t0; apply propext; simp only [bindC]; grind
    rw [he,replace_pin ((hp.bind hu hv).bind ha hb) hu]
    unfold links
    congr 1
    funext t0; apply propext; simp only [pin,bindC]; tauto
  · have he : (bindC (bindC (bindC P x u) c a) x w) = (bindC (bindC (bindC P w u) c a) x u) := by
      funext t0; apply propext; simp only [bindC]; grind
    rw [he,replace_pin ((hp.bind hw hu).bind hc ha) hu]
    unfold links
    congr 1
    funext t0; apply propext; simp only [pin,bindC]; tauto
  · have he : (bindC (bindC (bindC P x u) c a) a b) = (bindC (bindC (bindC P a b) b c) x u) := by
      funext t0; apply propext; simp only [bindC]; grind
    rw [he,replace_pin ((hp.bind ha hb).bind hb hc) hu]
    unfold links
    congr 1
    funext t0; apply propext; simp only [pin,bindC]; tauto
  · have he : (bindC (bindC (bindC P b c) x v) x w) = (bindC (bindC (bindC P v w) b c) x v) := by
      funext t0; apply propext; simp only [bindC]; grind
    rw [he,replace_pin ((hp.bind hv hw).bind hb hc) hv]
    unfold links
    congr 1
    funext t0; apply propext; simp only [pin,bindC]; tauto
  · have he : (bindC (bindC (bindC P b c) x v) a b) = (bindC (bindC (bindC P a b) b c) x v) := by
      funext t0; apply propext; simp only [bindC]; grind
    rw [he,replace_pin ((hp.bind ha hb).bind hb hc) hv]
    unfold links
    congr 1
    funext t0; apply propext; simp only [pin,bindC]; tauto
  · have he : (bindC (bindC (bindC P b c) c a) x w) = (bindC (bindC (bindC P a b) b c) x w) := by
      funext t0; apply propext; simp only [bindC]; grind
    rw [he,replace_pin ((hp.bind ha hb).bind hb hc) hw]
    unfold links
    congr 1
    funext t0; apply propext; simp only [pin,bindC]; tauto
  · exact isolated (((hp.bind hb hc).bind hc ha).bind ha hb)

def frame (n : ℕ) (d : Bool) (P : Cond) (x a b c u v w : Pt) :=
  eight d 1 1 (level n x * level n w / (level n a * level n b))
    (level n b * level n c / (level n x * level n u) / var 6)
    (level n c * level n a / (level n x * level n v) / var 7) (1/var 8)
    (links P u v v w) (links P u v a b) (links P w u c a)
    (links P a b b c) (links P v w b c) (links P a b b c) (links P a b b c) 0

theorem frame_eq (n d P x y a b c u v w)
    (eq : level n x * level n y = var 6 * level n a * level n u +
      var 7 * level n b * level n v + var 8 * level n c * level n w) :
    frame n d P x a b c u v w = frame n d P y u v w a b c := by
  unfold frame
  rw [links_swap P a b u v,links_swap P c a w u,links_swap P b c v w]
  exact flip_eight _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (lnz _ _) (lnz _ _) (lnz _ _) (lnz _ _) (lnz _ _) (lnz _ _) eq

theorem sh0 (n p) : sh n (p,0) = 1 := by
  simp [sh,normF,sw,div_self,mul_ne_zero (lnz _ _) (lnz _ _)]
theorem sh1 (n p) : sh n (p,1) = 1 := by
  simp [sh,normF,sw,div_self,mul_ne_zero (lnz _ _) (lnz _ _)]
theorem lg2 (n p) : lg n (p,2) = 1/var 8 := by
  simp [lg,normF,lw,coeff,div_self,mul_ne_zero (lnz _ _) (lnz _ _)]

theorem old_frame (n d P x) (h : freeOf x P) :
    ops n (triple (fun _ => x) ∅) term d P =
    frame n d (pin P x) x (aa x) (bb x) (cc x) (bb (cc x)) (cc (aa x)) (aa (bb x)) := by
  rw [expand3,sh0,sh1,lg2]
  refine collapse _ _ _ _ _ _ _ _ x (aa x) (bb x) (cc x) (bb (cc x)) (cc (aa x))
    (aa (bb x)) h ?_ ?_ ?_ ?_ ?_ ?_ <;> rcases x with ⟨i,j,k⟩ <;> simp [aa,bb,cc]

theorem new_frame (n d P x) (h : freeOf (up x) P) :
    ops n (triple (fun i => step i x) ∅) term d P =
    frame n d (pin P (up x)) (up x) (bb (cc x)) (cc (aa x)) (aa (bb x)) (aa x) (bb x) (cc x) := by
  rw [expand3,sh0,sh1,lg2]
  have e := collapse d 1 1
    (level n (up x) * level n (cc x) / (level n (bb (cc x)) * level n (cc (aa x))))
    (level n (cc (aa x)) * level n (aa (bb x)) / (level n (up x) * level n (aa x)) / var 6)
    (level n (aa (bb x)) * level n (bb (cc x)) / (level n (up x) * level n (bb x)) / var 7)
    (1/var 8) P (up x) (bb (cc x)) (cc (aa x)) (aa (bb x)) (aa x) (bb x) (cc x) h
    (by simp [bb,cc,up]) (by simp [cc,aa,up]) (by simp [aa,bb,up])
    (by rcases x with ⟨i,j,k⟩; simp [aa,up]) (by simp [bb,up]) (by simp [cc,up])
  refine Eq.trans ?_ e
  congr 1
  · change level n (cc x) * level n (up x) / (level n (cc (aa x)) * level n (bb (cc x))) = _
    rw [mul_comm,mul_comm (level n (cc (aa x)))]
  · change level n (aa (bb x)) * level n (cc (aa x)) / (level n (aa x) * level n (up x)) / var 6 = _
    rw [mul_comm,mul_comm (level n (aa x))]
  · change level n (bb (cc x)) * level n (aa (bb x)) / (level n (bb x) * level n (up x)) / var 7 = _
    rw [mul_comm,mul_comm (level n (bb x))]
  all_goals
    congr 1
    funext t
    apply propext
    simp only [short,long,bindC]
    exact and_congr (and_congr (and_congr Iff.rfl eq_comm) eq_comm) eq_comm

theorem local_move {n p} (h : wt p + 6 ≤ n) (b P) (h0 : freeOf p P) (h1 : freeOf (up p) P) :
    ops n (triple (fun _ => p) ∅) term b (pin P (up p)) =
    ops n (triple (fun i => step i p) ∅) term b (pin P p) := by
  have e : pin (pin P (up p)) p = pin (pin P p) (up p) := by
    funext c; apply propext; simp only [pin]; tauto
  rw [old_frame _ _ _ _ (h0.pin_free (up_inc _).ne'),
    new_frame _ _ _ _ (h1.pin_free (up_inc _).ne),e]
  exact frame_eq _ _ _ _ _ _ _ _ _ _ _ (cube_eq h)

theorem pin_bind (P x a b) : bindC (pin P x) a b = pin (bindC P a b) x := by
  funext c; apply propext; simp only [pin,bindC]; tauto

theorem Move.context {n U p} (m : Move n U p) (S : Finset Face) (hs : S ⊆ rest n U p)
    (b P) (h0 : freeOf p P) (h1 : freeOf (up p) P) :
    ops n S (ops n (triple (fun _ => p) ∅) term) b (pin P (up p)) =
    ops n S (ops n (triple (fun i => step i p) ∅) term) b (pin P p) := by
  induction S using Finset.induction_on generalizing b P with
  | empty => rw [ops_empty,ops_empty]; exact local_move m.hp _ _ h0 h1
  | @insert f S hf ih =>
    rcases f with ⟨r,i⟩
    have h := hs (Finset.mem_insert_self _ _)
    obtain ⟨hl,hr,hl',hr'⟩ := corners i r
    have a := m.avoid h le_rfl (hl.trans hl')
    have t := m.avoid h (hl.trans hl') le_rfl
    have l := m.avoid h hl hl'
    have u := m.avoid h hr hr'
    have hsub : S ⊆ rest n U p := fun _ hz => hs (Finset.mem_insert_of_mem hz)
    rw [ops_insert hf,ops_insert hf]
    simp only [short,long,pin_bind]
    rw [ih hsub b _ (h0.bind a.1 t.1) (h1.bind a.2 t.2),
      ih hsub (!b) _ (h0.bind l.1 u.1) (h1.bind l.2 u.2)]

theorem Move.invariant {n U p} (m : Move n U p) :
    partition n U = partition n (insert p U) := by
  unfold partition
  rw [m.old,m.new,m.old_pin,m.new_pin,ops_triple _ _ _ (by simp [rest]),
    ops_triple _ _ _ m.fresh]
  exact m.context _ (Finset.Subset.refl _) _ _ (outside_free _ _ _).1 (outside_free _ _ _).2

theorem invariant {n U} (h : ideal n U) : partition n U = partition n ∅ := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hn
    · rfl
    obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image U wt hn
    have ht : ideal n (U.erase p) := by
      refine ⟨fun t h' => h.1 t (Finset.mem_of_mem_erase h'),?_⟩
      intro r hr t ht
      obtain ⟨hne,hrU⟩ := Finset.mem_erase.mp hr
      refine Finset.mem_erase.mpr ⟨?_,h.2 r hrU t ht⟩
      rintro rfl
      have he := hmax r hrU
      rcases t with ⟨a,b,c⟩
      rcases r with ⟨x,y,z⟩
      simp [wt,Prod.mk_le_mk] at ht he hne
      omega
    have m : Move n (U.erase p) p := by
      refine ⟨h.1 p hp,Finset.notMem_erase _ _,?_,?_⟩
      · exact fun t hle hne => Finset.mem_erase.mpr ⟨hne,h.2 p hp t hle⟩
      · exact fun t hle e => (Finset.notMem_erase p U) (ht.2 _ e _ hle)
    have e := m.invariant
    rw [Finset.insert_erase hp] at e
    exact e.symm.trans (ih _ (Finset.erase_ssubset hp) ht)

-- The initial surface consists of three coordinate planes.
theorem plane0 (n x y z : ℕ) : ((x,y,z),0) ∈ fs n ∅ ↔ Box n (x,y,z) ∧ x = 0 := by
  rw [mem_fs]
  simp [AtSurf,step,aa]
  cases x <;> simp
theorem plane1 (n x y z : ℕ) : ((x,y,z),1) ∈ fs n ∅ ↔ Box n (x,y,z) ∧ y = 0 := by
  rw [mem_fs]
  simp [AtSurf,step,bb]
  cases y <;> simp
theorem plane2 (n x y z : ℕ) : ((x,y,z),2) ∈ fs n ∅ ↔ Box n (x,y,z) ∧ z = 0 := by
  rw [mem_fs]
  simp [AtSurf,step,cc]
  cases z <;> simp

theorem plane_cover {n p} (h : AtSurf n ∅ up p) : ∃ i, (p,i) ∈ fs n ∅ := by
  rcases p with ⟨_|x,_|y,_|z⟩
  all_goals first
    | exact ⟨0,(plane0 ..).mpr ⟨h.1,rfl⟩⟩
    | exact ⟨1,(plane1 ..).mpr ⟨h.1,rfl⟩⟩
    | exact ⟨2,(plane2 ..).mpr ⟨h.1,rfl⟩⟩
    | exact False.elim (Finset.notMem_empty _ (h.2.2 (x,y,z) rfl))

theorem plane_label {n p i} (h : (p,i) ∈ fs n ∅) :
    label p = label (other i p) ∧ label (left i p) ≠ label (right i p) := by
  rcases p with ⟨x,y,z⟩
  fin_cases i
  · obtain ⟨_,rfl⟩ := (plane0 ..).mp h
    simp [label,left,right,other,bb,cc]
    omega
  · obtain ⟨_,rfl⟩ := (plane1 ..).mp h
    simp [label,left,right,other,aa,cc]
    omega
  · obtain ⟨_,rfl⟩ := (plane2 ..).mp h
    simp [label,left,right,other,aa,bb]
    omega

theorem higher (p i) : rk p < rk (left i p) ∧ rk p < rk (right i p) ∧
    rk p < rk (other i p) := by
  fin_cases i <;> simp [rk,left,right,other,aa,bb,cc] <;> omega

theorem impossible_ops {P} (h : ∀ c, ¬ P c) (n S b) : ops n S term b P = 0 := by
  induction S using Finset.induction_on generalizing P b with
  | empty =>
    rw [ops_empty]
    exact if_neg (fun ⟨c,hc,_⟩ => h c hc)
  | insert f S hf ih =>
    rw [ops_insert hf,ih (P := short f P) (fun c hc => h c hc.1),
      ih (P := long f P) (fun c hc => h c hc.1)]
    simp

theorem frozen {n S} (sub : S ⊆ fs n ∅) (P : Cond) (hL : P label)
    (h : ∀ c, P c → ∀ t, c t ≠ label t → ∃ i, (t,i) ∈ S) :
    ops n S term false P = ∏ f ∈ S, sh n f := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [ops_empty,Finset.prod_empty]
      apply if_pos
      refine ⟨label,hL,fun c hc => ?_⟩
      funext t
      by_contra ht
      obtain ⟨i,hi⟩ := h c hc t ht
      exact Finset.notMem_empty _ hi
    obtain ⟨⟨p,i⟩,hf,hmax⟩ := Finset.exists_max_image S (fun f => rk f.1) hne
    have fixed (c) (hc : P c) (r) (hr : rk p < rk r) : c r = label r := by
      by_contra e
      obtain ⟨j,hj⟩ := h c hc r e
      exact (not_lt_of_ge (hmax (r,j) hj)) hr
    obtain ⟨l,r,o⟩ := higher p i
    obtain ⟨hs,hl⟩ := plane_label (sub hf)
    have dead (c) : ¬ long (p,i) P c := by
      rintro ⟨hc,e⟩
      exact hl ((fixed c hc _ l).symm.trans (e.trans (fixed c hc _ r)))
    have live : short (p,i) P label := ⟨hL,hs⟩
    have next (c) (hc : short (p,i) P c) (t) (ht : c t ≠ label t) :
        ∃ j, (t,j) ∈ S.erase (p,i) := by
      obtain ⟨j,hj⟩ := h c hc.1 t ht
      refine ⟨j,Finset.mem_erase.mpr ⟨?_,hj⟩⟩
      intro e
      obtain rfl : t = p := congrArg Prod.fst e
      exact ht (hc.2.trans ((fixed c hc.1 _ o).trans hs.symm))
    have eq := ih _ (Finset.erase_ssubset hf) ((Finset.erase_subset _ _).trans sub) _ live next
    conv_lhs => rw [← Finset.insert_erase hf]
    rw [ops_insert (Finset.notMem_erase _ _),eq,impossible_ops dead,mul_zero,add_zero]
    exact Finset.mul_prod_erase _ _ hf

-- Telescope the normalized weights first in the second coordinate, then the first.
theorem telescope (f : ℕ → Fld) (hf : ∀ i, f i ≠ 0) (m : ℕ) :
    ∏ i ∈ Finset.range m, (f i / f (i+1)) = f 0 / f m := by
  induction m with
  | zero => simp [hf]
  | succ m ih =>
    rw [Finset.prod_range_succ,ih,div_mul_div_cancel₀ (hf _)]

theorem sh2 (n x y) :
    sh n ((x,y,0),2) =
      (level n (x,y,0) / level n (x+1,y,0)) /
      (level n (x,y+1,0) / level n (x+1,y+1,0)) := by
  change _ / (if (2 : Ax) = 2 then _ else _) = _
  rw [if_pos rfl]
  change level n (x,y,0) * level n (x+1,y+1,0) /
    (level n (x+1,y,0) * level n (x,y+1,0)) = _
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem row (n x : ℕ) : ∏ y ∈ Finset.range (n+1), sh n ((x,y,0),2) =
    level n (x,0,0) / level n (x+1,0,0) := by
  simp_rw [sh2]
  rw [telescope (fun y => level n (x,y,0) / level n (x+1,y,0))
    (fun y => div_ne_zero (lnz _ _) (lnz _ _))]
  have h (i : ℕ) : level n (i,n+1,0) = 1 := if_neg (by simp [wt]; omega)
  rw [h,h,div_one,div_one]

def square (n : ℕ) := Finset.range (n+1) ×ˢ Finset.range (n+1)
def horizontal (t : ℕ × ℕ) : Face := ((t.1,t.2,0),2)

theorem plane_prod (n) :
    ∏ f ∈ fs n ∅, sh n f = ∏ t ∈ square n, sh n (horizontal t) := by
  have sub : (square n).image horizontal ⊆ fs n ∅ := by
    intro f hf
    obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hf
    simpa [horizontal,plane2,Box,square] using h
  rw [← Finset.prod_subset sub, Finset.prod_image]
  · exact fun ⟨x,y⟩ _ ⟨u,v⟩ _ h => by simpa [horizontal] using h
  · rintro ⟨⟨x,y,z⟩,i⟩ hf ho
    fin_cases i
    · exact sh0 _ _
    · exact sh1 _ _
    · obtain ⟨hb,rfl⟩ := (plane2 ..).mp hf
      exact (ho (Finset.mem_image.mpr ⟨(x,y),by simpa [square,Box] using hb,rfl⟩)).elim

theorem base (n : ℕ) : partition n ∅ = somos n := by
  have h : ∀ c, pins n ∅ c → ∀ t, c t ≠ label t → ∃ i, (t,i) ∈ fs n ∅ :=
    fun c hc t ht => plane_cover (by_contra fun e => ht (hc t e))
  unfold partition
  rw [frozen (Finset.Subset.refl _) _ (fun _ _ => rfl) h,plane_prod,square,Finset.prod_product]
  simp only [horizontal,row]
  rw [telescope (fun i => level n (i,0,0)) (fun i => lnz _ _)]
  simp [level,wt]

-- On the last surface every corner is either an initial variable or one.
def full (n : ℕ) : Finset Pt := (box n).filter fun p => wt p + 6 ≤ n

theorem mem_full {p n} : p ∈ full n ↔ wt p + 6 ≤ n := by
  rw [full,Finset.mem_filter,mem_box]
  exact and_iff_right_of_imp (by unfold Box wt; omega)

theorem wt_mono {p q : Pt} (h : p ≤ q) : wt p ≤ wt q := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨a,b,c⟩
  simp [wt,Prod.mk_le_mk] at *
  omega

theorem full_ideal (n) : ideal n (full n) := by
  refine ⟨fun _ h => mem_full.mp h,?_⟩
  intro p hp t ht
  exact mem_full.mpr (le_trans (Nat.add_le_add_right (wt_mono ht) 6) (mem_full.mp hp))

theorem both_mul {x y} (hx : L x ∧ L x⁻¹) (hy : L y ∧ L y⁻¹) :
    L (x*y) ∧ L (x*y)⁻¹ := by
  rw [mul_inv_rev]
  exact ⟨hx.1.mul hy.1,hy.2.mul hx.2⟩

theorem face_L {n f} (h : f ∈ fs n (full n)) : L (sh n f) ∧ L (lg n f) := by
  rcases f with ⟨p,i⟩
  have hp : n < wt p + 6 := lt_of_not_ge (fun e => (mem_fs.mp h).2.1 (mem_full.mpr e))
  have he (q : Pt) (hq : p ≤ q) : L (level n q) ∧ L (level n q)⁻¹ :=
    endL (hp.trans_le (Nat.add_le_add_right (wt_mono hq) _))
  obtain ⟨hl,hr,ho,_⟩ := corners i p
  have a : L (sw n (p,i)) ∧ L (sw n (p,i))⁻¹ := both_mul (he _ le_rfl) (he _ (hl.trans ho))
  have b : L (lw n (p,i)) ∧ L (lw n (p,i))⁻¹ := both_mul (he _ hl) (he _ hr)
  have c : L (normF n (p,i))⁻¹ := by unfold normF; split <;> first | exact a.2 | exact b.2
  have d : L (coeff i)⁻¹ := by fin_cases i <;> exact L.iv _
  unfold sh lg
  simp only [div_eq_mul_inv]
  exact ⟨a.1.mul c,(b.1.mul c).mul d⟩

theorem ops_L {n S} (hs : S ⊆ fs n (full n)) (P b) : L (ops n S term b P) := by
  induction S using Finset.induction_on generalizing P b with
  | empty =>
    rw [ops_empty]
    unfold term Z
    split
    · exact L.one
    · exact L.zero
  | insert f S hf ih =>
    obtain ⟨l,r⟩ := face_L (hs (Finset.mem_insert_self _ _))
    have h := ih (fun _ h => hs (Finset.mem_insert_of_mem h))
    have ch : L (charge b) := by
      unfold charge
      split
      · exact ((L.v 6).mul (L.v 7)).mul (L.v 8)
      · exact L.one
    rw [ops_insert hf]
    exact (l.mul (h _ _)).add ((r.mul ch).mul (h _ _))

theorem positive (n : ℕ) : L (somos n) := by
  rw [← base n,← invariant (full_ideal n)]
  exact ops_L (Finset.Subset.refl _) _ _

end

end OMA.S_mo_390055

theorem OMA.solution : type_of% @OMA.S_mo_390055.main := by
  intro n
  exact OMA.S_mo_390055.finish n (OMA.S_mo_390055.positive n)
