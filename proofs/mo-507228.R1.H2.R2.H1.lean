import OMAReductions.R_mo_507228_R1_H2_R2
import Mathlib

/-!
A short vector in a rectangular grid gives a nonzero norm of size
below 5m. Normalization uses the ramified factor at 3 and the inert
factor at 2. Two integral reflections reduce the representative until
the coordinates have the same sign. The construction permits composite
moduli and keeps track of the prescribed root up to conjugation.

Joint work with Codex d6d80914 and Antigravity 62c1c436, who audited
the mathematics independently.
-/

namespace TripledLattice

private lemma even_pair {u v : ℤ} (h : (u^2+9*u*v+3*v^2)%2=0) :
    u%2=0 ∧ v%2=0 := by
  have hh : ∀ a b : ZMod 2, a^2+9*a*b+3*b^2=0 → a=0 ∧ b=0 := by decide
  have hz : ((u^2+9*u*v+3*v^2 : ℤ) : ZMod 2) = 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_of_emod_eq_zero h)
  push_cast at hz
  obtain ⟨hu,hv⟩ := hh _ _ hz
  exact ⟨Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu),
         Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hv)⟩

private lemma nonzero (u v : ℤ) (e : u^2+9*u*v+3*v^2=0) : u=0 ∧ v=0 := by
  by_contra hn
  obtain ⟨a,b⟩ := even_pair (u:=u) (v:=v) (by omega)
  obtain ⟨s,rfl⟩ := Int.dvd_of_emod_eq_zero a
  obtain ⟨t,rfl⟩ := Int.dvd_of_emod_eq_zero b
  have h := nonzero s t (by linarith)
  omega
termination_by u.natAbs+v.natAbs
decreasing_by omega

set_option maxHeartbeats 1300000 in
private lemma small {m : ℤ} (hm : 1 < m) (h2 : m%2=1) (w : ℤ) :
    ∃ u v : ℤ, ¬(u=0 ∧ v=0) ∧ m ∣ u+w*v ∧
      -5*m < u^2+9*u*v+3*v^2 ∧ u^2+9*u*v+3*v^2 < 5*m := by
  let M := m.toNat
  have em : (M : ℤ) = m := by unfold M; omega
  let a := (16*M).sqrt
  let b := (M/4).sqrt
  have aa : 16*M < (a+1)^2 := by simpa [a,pow_two] using Nat.lt_succ_sqrt (16*M)
  have bb : M/4 < (b+1)^2 := by simpa [b,pow_two] using Nat.lt_succ_sqrt (M/4)
  have card : 2*M < (a+1)*(b+1) := by
    have q := Nat.mul_lt_mul_of_lt_of_lt aa (show M < 4*((b+1)^2) by omega)
    by_contra! h
    nlinarith [Nat.mul_self_le_mul_self h]
  let f : Fin (a+1) × Fin (b+1) → Fin 2 × Fin M := fun z =>
    ⟨⟨(((z.1.val:ℤ)-(z.2.val:ℤ)) % 2).toNat, by omega⟩,
     ⟨(((z.1.val:ℤ)+(2*w-9)*z.2.val)%m).toNat,
       by have := Int.emod_lt_of_pos ((z.1.val:ℤ)+(2*w-9)*z.2.val) (by omega : 0 < m); omega⟩⟩
  have size : Fintype.card (Fin 2 × Fin M) <
      Fintype.card (Fin (a+1) × Fin (b+1)) := by simpa using card
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f size
  have e1 := congrArg (fun z : Fin 2 × Fin M => z.1.val) he
  have e2 := congrArg (fun z : Fin 2 × Fin M => z.2.val) he
  dsimp [f] at e1 e2
  let A := (x.1.val:ℤ)-y.1.val
  let v := (x.2.val:ℤ)-y.2.val
  have par : (A-v)%2=0 := by unfold A v; omega
  obtain ⟨t,ht⟩ := Int.dvd_of_emod_eq_zero par
  let u := t-4*v
  have eu : 2*u+9*v=A := by unfold u; omega
  refine ⟨u,v,?_,?_,?_⟩
  · intro hn
    apply hxy
    apply Prod.ext <;> apply Fin.ext <;> dsimp [A,v] at * <;> omega
  · have e3 : (x.1.val+(2*w-9)*x.2.val)%m = (y.1.val+(2*w-9)*y.2.val)%m := by
      have ex := Int.emod_nonneg ((x.1.val:ℤ)+(2*w-9)*x.2.val) (by omega : m≠0)
      have ey := Int.emod_nonneg ((y.1.val:ℤ)+(2*w-9)*y.2.val) (by omega : m≠0)
      omega
    obtain ⟨c,hc⟩ : m ∣ (x.1.val+(2*w-9)*x.2.val:ℤ) - (y.1.val+(2*w-9)*y.2.val:ℤ) :=
      Int.modEq_iff_dvd.mp e3.symm
    have ee : 2*(u+w*v)=m*c := by
      unfold A v at eu
      unfold v
      linear_combination eu+hc
    have odd : m-2*(m/2)=1 := by omega
    refine ⟨u+w*v-(m/2)*c,?_⟩
    linear_combination -(u+w*v)*odd - (m/2)*ee
  · have AS : (a:ℤ)^2 ≤ 16*m := by rw [← em]; exact_mod_cast (show a^2 ≤ 16*M by simpa [a,pow_two] using Nat.sqrt_le (16*M))
    have BS : 4*(b:ℤ)^2 ≤ m := by
      have h : b^2 ≤ M/4 := by simpa [b,pow_two] using Nat.sqrt_le (M/4)
      rw [← em]
      exact_mod_cast (show 4*b^2 ≤ M by omega)
    have ha : -(a:ℤ) ≤ A ∧ A ≤ (a:ℤ) := by unfold A; omega
    have hb : -(b:ℤ) ≤ v ∧ v ≤ (b:ℤ) := by unfold v; omega
    have p : A^2 ≤ (a:ℤ)^2 := by nlinarith
    have q : v^2 ≤ (b:ℤ)^2 := by nlinarith
    rw [← eu] at p
    constructor <;> nlinarith [sq_nonneg v, sq_nonneg (2*u+9*v)]

private lemma mod3 {x y m z : ℤ} (hm : m%3=1) (e : x^2+9*x*y+3*y^2=m*z) :
    z%3≠2 ∧ (z%3=0 → x%3=0) := by
  have h : x^2 % 3 = z % 3 := by
    have hh := congrArg (fun t : ℤ => t%3) e
    simpa [Int.add_emod,Int.mul_emod,hm] using hh
  rw [sq,Int.mul_emod] at h
  have he : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases he with a|a|a <;> rw [a] at h <;> norm_num at h <;> omega

private lemma cancel3 {m x : ℤ} (hm : m%3=1) (h : m ∣ 3*x) : m ∣ x := by
  obtain ⟨z,hz⟩ := h
  have e3 : m-3*(m/3)=1 := by omega
  refine ⟨x-(m/3)*z,?_⟩
  linear_combination -x*e3 - (m/3)*hz

set_option maxHeartbeats 1300000 in
private lemma represent {m w : ℤ} (hm : 1 < m) (h3 : m%3=1) (h2 : m%2=1)
    (hw : m ∣ w^2-9*w+3) :
    ∃ u v : ℤ, u^2+9*u*v+3*v^2=m ∧ m ∣ u+w*v := by
  obtain ⟨x,y,hne,hxy,lo,hi⟩ := small hm h2 w
  obtain ⟨f,hf⟩ := hw
  obtain ⟨a,ha⟩ := hxy
  obtain ⟨z,hz⟩ : m ∣ x^2+9*x*y+3*y^2 := by
    refine ⟨(x+(9-w)*y)*a+y^2*f,?_⟩
    linear_combination (x+(9-w)*y)*ha+y^2*hf
  have zp : -5 < z ∧ z < 5 := by
    constructor <;> by_contra! h <;> nlinarith
  have nz : z ≠ 0 := by
    rintro rfl
    apply hne
    exact nonzero _ _ (by linarith)
  have he := mod3 h3 hz
  have cases : z=1 ∨ z=4 ∨ z= -2 ∨ z=3 ∨ z= -3 := by omega
  rcases cases with h|h|h|h
  · exact ⟨x,y,by rw [h] at hz; linarith, a,ha⟩
  · obtain ⟨hx,hy⟩ := even_pair (u:=x) (v:=y) (by rw [h] at hz; omega)
    obtain ⟨s,rfl⟩ := Int.dvd_of_emod_eq_zero hx
    obtain ⟨t,rfl⟩ := Int.dvd_of_emod_eq_zero hy
    rw [h] at hz
    refine ⟨s,t,by linarith, s+w*t-(m/2)*a, ?_⟩
    have e2 : m-2*(m/2)=1 := by omega
    linear_combination -(s+w*t)*e2 - (m/2)*ha
  · rw [h] at hz
    obtain ⟨hx,hy⟩ := even_pair (u:=x) (v:=y) (by omega)
    obtain ⟨s,rfl⟩ := Int.dvd_of_emod_eq_zero hx
    obtain ⟨t,rfl⟩ := Int.dvd_of_emod_eq_zero hy
    have hh : 2*(s^2+9*s*t+3*t^2)= -m := by linarith
    omega
  · have hx := he.2 (by omega)
    obtain ⟨s,rfl⟩ := Int.dvd_of_emod_eq_zero hx
    have hq : y^2+9*y*s+3*s^2=m*(z/3) := by
      rcases h with eq|eq <;> rw [eq] at hz ⊢ <;> norm_num <;> linarith
    have hh3 := mod3 h3 hq
    have hz3 : z=3 := by omega
    rw [hz3] at hz
    refine ⟨y+9*s,-s,by linarith,?_⟩
    apply cancel3 h3
    refine ⟨(9-w)*a+y*f,?_⟩
    linear_combination (9-w)*ha+y*hf

set_option maxHeartbeats 1500000 in
private lemma positive {m w : ℤ} (hm : 1 < m) (h3 : m%3=1)
    (hw : m ∣ w^2-9*w+3) (X Y : ℤ)
    (he : X^2+9*X*Y+3*Y^2=m) (ha : m ∣ X+w*Y) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u^2+9*u*v+3*v^2=m ∧
      (m ∣ u+w*v ∨ m ∣ u+(9-w)*v) := by
  obtain ⟨x,y,hx,e,a,sz⟩ : ∃ x y : ℤ, 0 ≤ x ∧ x^2+9*x*y+3*y^2=m ∧
      m ∣ x+w*y ∧ x.natAbs+y.natAbs=X.natAbs+Y.natAbs := by
    rcases le_total 0 X with h|h
    · exact ⟨X,Y,h,he,ha,rfl⟩
    · refine ⟨-X,-Y,by omega,by linarith,?_,by omega⟩
      rw [show -X+w*(-Y)= -(X+w*Y) by ring]
      exact dvd_neg.mpr ha
  have px : 0<x := by
    by_contra! h
    have z : x=0 := by omega
    rw [z] at e
    simp at e
    omega
  by_cases py : 0<y
  · exact ⟨x,y,px,py,e,Or.inl a⟩
  have ny : y < 0 := by
    by_contra! hy
    have z : y=0 := by omega
    rw [z] at a e
    simp at a e
    have le := Int.le_of_dvd px a
    have : 2 ≤ x := by omega
    nlinarith
  obtain ⟨c,hc⟩ := a
  obtain ⟨f,hf⟩ := hw
  obtain ⟨p,q,ep,ap,sz'⟩ : ∃ p q : ℤ, p^2+9*p*q+3*q^2=m ∧
      m ∣ p+(9-w)*q ∧ p.natAbs+q.natAbs<x.natAbs+y.natAbs := by
    by_cases h : 0 < 2*x+9*y
    · exact ⟨x+9*y,-y,by linarith,⟨c,by linear_combination hc⟩,by omega⟩
    · have h' : 3*x < -2*y := by
        by_contra! ht
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) px.le,
          mul_nonpos_of_nonneg_of_nonpos (show 0≤3*x+2*y by linarith) ny.le]
      exact ⟨-x,3*x+y,by linarith,
        ⟨(26-3*w)*c+3*y*f,by linear_combination (26-3*w)*hc+3*y*hf⟩,by omega⟩
  have hww : m ∣ (9-w)^2-9*(9-w)+3 := ⟨f,by linear_combination hf⟩
  obtain ⟨u,v,hu,hv,ee,hh⟩ := positive hm h3 hww p q ep ap
  rw [show 9-(9-w)=w by ring] at hh
  exact ⟨u,v,hu,hv,ee,hh.symm⟩
termination_by X.natAbs+Y.natAbs
decreasing_by omega

theorem norm_lattice : ∀ m w : ℤ, 1 < m → m % 3 = 1 → m % 2 = 1 →
    m ∣ w^2-9*w+3 → ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u^2+9*u*v+3*v^2=m ∧
      (m ∣ u+w*v ∨ m ∣ u+(9-w)*v) := by
  intro m w hm h3 h2 hw
  obtain ⟨u,v,e,a⟩ := represent hm h3 h2 hw
  exact positive hm h3 hw u v e a

end TripledLattice

theorem OMA.solution : OMA.R_mo_507228_R1_H2_R2.H1 := TripledLattice.norm_lattice
