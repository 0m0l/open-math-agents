/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 7f81cbebe391e6b63d3910db3f1695810f055b36).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a206622.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_oeis_a206622

namespace OA206622
open Finset PowerSeries

structure Pt (k : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  deg : a*b+c*d=k

namespace Pt
variable {k q : ℕ}

theorem ext4 {x y : Pt k} (a : x.a=y.a) (b : x.b=y.b) (c : x.c=y.c) (d : x.d=y.d) : x=y := by
  cases x; cases y; simp_all

abbrev Idx (k : ℕ) := (i : (antidiagonal k : Finset (ℕ × ℕ))) ×
  (i.val.1.divisorsAntidiagonal ×ˢ i.val.2.divisorsAntidiagonal : Finset _)

theorem coords {a b n : ℕ} (h : (a,b) ∈ n.divisorsAntidiagonal) : 0<a ∧ 0<b ∧ a*b=n := by
  obtain ⟨e,hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change a*b=n at e
  have hne : a*b ≠ 0 := by rwa [e]
  exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hne),Nat.pos_of_ne_zero (right_ne_zero_of_mul hne),e⟩

def unpack (i : Idx k) : Pt k := by
  have l := coords (mem_product.mp i.2.property).1
  have r := coords (mem_product.mp i.2.property).2
  exact ⟨i.2.val.1.1,i.2.val.1.2,i.2.val.2.1,i.2.val.2.2,l.1,l.2.1,r.1,r.2.1,by
    rw [l.2.2,r.2.2]
    exact mem_antidiagonal.mp i.1.property⟩

def pack (x : Pt k) : Idx k :=
  ⟨⟨(x.a*x.b,x.c*x.d),mem_antidiagonal.mpr x.deg⟩,
    ⟨((x.a,x.b),(x.c,x.d)),mem_product.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
    ⟨rfl,Nat.mul_ne_zero x.ha.ne' x.hb.ne'⟩,Nat.mem_divisorsAntidiagonal.mpr
    ⟨rfl,Nat.mul_ne_zero x.hc.ne' x.hd.ne'⟩⟩⟩⟩

def index (k : ℕ) : Idx k ≃ Pt k where
  toFun := unpack
  invFun := pack
  right_inv _ := rfl
  left_inv := by
    rintro ⟨⟨⟨i,j⟩,hi⟩,⟨⟨⟨a,b⟩,⟨c,d⟩⟩,h⟩⟩
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨_,_,rfl⟩ := coords h₁
    obtain ⟨_,_,rfl⟩ := coords h₂
    rfl

noncomputable instance : Fintype (Pt k) := Fintype.ofEquiv _ (index k)

def tr (x : Pt k) : Pt k := ⟨x.b,x.a,x.d,x.c,x.hb,x.ha,x.hd,x.hc,by simpa [Nat.mul_comm] using x.deg⟩
def rt (x : Pt k) (h : x.d<x.b) : Pt k :=
  ⟨x.a,x.b-x.d,x.c+x.a,x.d,x.ha,by omega,by have := x.hc; omega,x.hd,by
    have := x.deg
    nlinarith only [this, congrArg (x.a * ·) (Nat.sub_add_cancel h.le)]⟩
def lt (x : Pt k) (h : x.b<x.d) : Pt k :=
  ⟨x.a+x.c,x.b,x.c,x.d-x.b,by have := x.ha; omega,x.hb,x.hc,by omega,by
    have := x.deg
    nlinarith only [this, congrArg (x.c * ·) (Nat.sub_add_cancel h.le)]⟩
def fwd (x : Pt k) : Pt k := if h : x.d<x.b then x.rt h else if h : x.b<x.d then x.lt h else x.tr
def bwd (x : Pt k) : Pt k := x.tr.fwd.tr

theorem bf (x : Pt k) : x.fwd.bwd=x := by
  have := x.ha
  have := x.hc
  by_cases r : x.d < x.b
  · simp [fwd,bwd,r,rt,tr,lt,show ¬x.c+x.a<x.a by omega,show x.a<x.c+x.a by omega]
    apply ext4 <;> dsimp ; omega
  · by_cases l : x.b < x.d
    · simp [fwd,bwd,r,l,rt,tr,lt,show x.c<x.a+x.c by omega]
      apply ext4 <;> dsimp ; omega
    · simp [fwd,bwd,tr,show x.b=x.d by omega]
      apply ext4 <;> dsimp ; omega

def step (k : ℕ) : Pt k ≃ Pt k := ⟨fwd,bwd,bf,fun x => congrArg tr (bf x.tr)⟩

def vis (p : ℕ) (x : Pt k) : Prop := ¬(p ∣ x.b ∧ p ∣ x.d)
def aln (x : Pt k) (z : ZMod q) : Prop := (x.a : ZMod q) = z*x.d ∧ (x.c : ZMod q) = -(z*x.b)
def ok (p : ℕ) (x : Pt k) (z : ZMod q) : Prop := x.vis p ∧ x.aln z

theorem ok_rt (p : ℕ) (x : Pt k) (z : ZMod q) (h : x.d<x.b) : (x.rt h).ok p z ↔ x.ok p z := by
  simp only [ok,vis,aln,rt,Nat.cast_sub h.le,Nat.cast_add]
  constructor
  · rintro ⟨v,ha,hc⟩
    refine ⟨fun ⟨b,d⟩ => v ⟨Nat.dvd_sub b d,d⟩,ha,?_⟩
    linear_combination hc - ha
  · rintro ⟨v,ha,hc⟩
    refine ⟨fun ⟨b,d⟩ => v ⟨Nat.sub_add_cancel h.le ▸ dvd_add b d,d⟩,ha,?_⟩
    linear_combination hc + ha

theorem ok_lt (p : ℕ) (x : Pt k) (z : ZMod q) (h : x.b<x.d) : (x.lt h).ok p z ↔ x.ok p z := by
  simp only [ok,vis,aln,lt,Nat.cast_sub h.le,Nat.cast_add]
  constructor
  · rintro ⟨v,ha,hc⟩
    refine ⟨fun ⟨b,d⟩ => v ⟨b,Nat.dvd_sub d b⟩,?_,hc⟩
    linear_combination ha - hc
  · rintro ⟨v,ha,hc⟩
    refine ⟨fun ⟨b,d⟩ => v ⟨b,Nat.sub_add_cancel h.le ▸ dvd_add d b⟩,?_,hc⟩
    linear_combination ha + hc

def ht (b d : ℕ) : ZMod q :=
  if b%2=1 then if d%2=1 then ((b:ZMod q)+d)^2 else (d:ZMod q)^2
  else if d%2=1 then (b:ZMod q)^2 else 0

def wt (b d : ℕ) : ZMod q := if b%2=1 ∧ d%2=1 then (b:ZMod q)*d else 0

theorem ht_symm (b d : ℕ) : (ht b d : ZMod q) = ht d b := by
  unfold ht; split_ifs <;> try rfl
  rw [add_comm]

theorem wt_symm (b d : ℕ) : (wt b d : ZMod q) = wt d b := by simp [wt,and_comm,mul_comm]

theorem ht_step {b d : ℕ} (h : d≤b) : (ht b d : ZMod q) - ht (b-d) d = 4 * wt b d := by
  unfold ht wt
  split_ifs <;> try omega
  all_goals push_cast [Nat.cast_sub h] ; ring

noncomputable def height (p : ℕ) (z : ZMod q) (x : Pt k) : ZMod q := by
  classical
  exact if x.ok p z then z^4 * ht x.b x.d else 0

noncomputable def mon (p : ℕ) (z : ZMod q) (x : Pt k) : ZMod q := by
  classical
  exact if x.ok p z then z^4 * wt x.b x.d else 0

noncomputable def edge (p : ℕ) (z : ZMod q) (x : Pt k) : ZMod q :=
  if x.b=x.d then height p z x.tr else 0

theorem telescope (p : ℕ) (z : ZMod q) (x : Pt k) :
    height p z x - height p z x.fwd + edge p z x = 4 * mon p z x := by
  classical
  by_cases r : x.d < x.b
  · rw [fwd,dif_pos r]
    simp only [height,mon,ok_rt,edge,if_neg (show x.b≠x.d by omega),add_zero]
    split_ifs <;> try simp
    change z^4 * ht x.b x.d - z^4 * ht (x.b-x.d) x.d = _
    linear_combination z^4 * (ht_step (q:=q) r.le)
  · by_cases l : x.b < x.d
    · rw [fwd,dif_neg r,dif_pos l]
      simp only [height,mon,ok_lt,edge,if_neg l.ne,add_zero]
      split_ifs <;> try simp
      change z^4 * ht x.b x.d - z^4 * ht x.b (x.d-x.b) = _
      rw [ht_symm x.b x.d,ht_symm x.b (x.d-x.b),wt_symm x.b x.d]
      linear_combination z^4 * (ht_step (q:=q) l.le)
    · have e : x.b=x.d := by omega
      rw [fwd,dif_neg r,dif_neg l,edge,if_pos e,sub_add_cancel]
      simp only [height,mon,e,ht,wt,and_self]
      split_ifs <;> ring

variable {p s : ℕ}
theorem align (hp : p.Prime) (hs : 0<s) (hk : p^s ∣ k)
    (x : Pt k) (v : x.vis p) : ∃! z : ZMod (p^s), x.aln z := by
  have hzero : (k : ZMod (p^s)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hk
  have e : (x.a : ZMod (p^s))*x.b + x.c*x.d = 0 := by
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,x.deg,hzero]
  by_cases hb : p ∣ x.b
  · have hd : ¬ p ∣ x.d := fun h => v ⟨hb,h⟩
    have u := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 hd)
    refine ⟨x.a*(x.d : ZMod (p^s))⁻¹, ⟨?_,?_⟩,?_⟩
    · linear_combination -(x.a : ZMod (p^s)) * u
    · linear_combination (x.d : ZMod (p^s))⁻¹ * e - (x.c : ZMod (p^s))*u
    · intro z hz
      linear_combination -(x.d : ZMod (p^s))⁻¹ * hz.1 - z*u
  · have u := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 hb)
    refine ⟨-(x.c : ZMod (p^s))*(x.b : ZMod (p^s))⁻¹, ⟨?_,?_⟩,?_⟩
    · linear_combination (x.b : ZMod (p^s))⁻¹ * e - (x.a : ZMod (p^s))*u
    · linear_combination -(x.c : ZMod (p^s)) * u
    · intro z hz
      linear_combination (x.b : ZMod (p^s))⁻¹ * hz.2 - z*u

noncomputable def raw (p s : ℕ) (x : Pt k) : ZMod (p^s) :=
  if x.b%2=1 ∧ x.d%2=1 then
    if p ∣ x.b then if p ∣ x.d then 0 else -(x.a : ZMod (p^s))^3*x.c*((x.d : ZMod (p^s))⁻¹)^2
    else if p ∣ x.d then -(x.c : ZMod (p^s))^3*x.a*((x.b : ZMod (p^s))⁻¹)^2
    else (x.a : ZMod (p^s))^2*x.c^2*(x.b : ZMod (p^s))⁻¹*(x.d : ZMod (p^s))⁻¹
  else 0

theorem raw_eq (hp : p.Prime) (hs : 0<s) (x : Pt k) (z : ZMod (p^s)) (hv : x.ok p z) :
    raw p s x = mon p z x := by
  classical
  rw [mon,if_pos hv]
  obtain ⟨v,ha,hc⟩ := hv
  by_cases odd : x.b%2=1 ∧ x.d%2=1
  · simp only [raw,wt,if_pos odd]
    by_cases b : p ∣ x.b
    · have d : ¬ p ∣ x.d := fun h => v ⟨b,h⟩
      rw [if_pos b,if_neg d,ha,hc]
      have u := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 d)
      linear_combination z^4*x.b*((x.d : ZMod (p^s))^2*(x.d : ZMod (p^s))⁻¹+x.d)*u
    · rw [if_neg b]
      have u := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 b)
      by_cases d : p ∣ x.d
      · rw [if_pos d,ha,hc]
        linear_combination z^4*x.d*((x.b : ZMod (p^s))^2*(x.b : ZMod (p^s))⁻¹+x.b)*u
      · rw [if_neg d,ha,hc]
        have wd := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).2 d)
        linear_combination z^4*x.b*x.d*((x.d : ZMod (p^s))*(x.d : ZMod (p^s))⁻¹)*u + z^4*x.b*x.d*wd
  · simp [raw,wt,odd]

theorem sum_raw (hp : p.Prime) (hs : 0<s) (hp5 : 5≤p) (hk : p^s ∣ k)
    (hedge : letI : NeZero (p^s) := ⟨pow_ne_zero s hp.ne_zero⟩
      (∑ (x : Pt k), ∑ z : ZMod (p^s), edge p z x) = 0) :
    ∑ x : Pt k, raw p s x = 0 := by
  classical
  have : NeZero (p^s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have eq (x : Pt k) : raw p s x = ∑ z : ZMod (p^s), mon p z x := by
    by_cases h : x.vis p
    · obtain ⟨z,hz,hu⟩ := align hp hs hk x h
      rw [Finset.sum_eq_single z]
      · exact raw_eq hp hs x z ⟨h,hz⟩
      · intro y _ hy
        exact if_neg (fun hv : x.ok p y => hy (hu y hv.2))
      · simp
    · have hh : p ∣ x.b ∧ p ∣ x.d := by simpa [vis] using h
      simp [raw,hh.1,hh.2,mon,ok,h]
  simp_rw [eq]
  have hu : IsUnit (4 : ZMod (p^s)) := (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=4) hp hs).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have he (z : ZMod (p^s)) : 4 * ∑ x : Pt k, mon p z x = ∑ x : Pt k, edge p z x := by
    rw [mul_sum]
    have hstep := (step k).sum_comp (height p z)
    change ∑ x : Pt k, height p z x.fwd = _ at hstep
    simp_rw [← telescope p z,sum_add_distrib,sum_sub_distrib,hstep,sub_self,zero_add]
  apply hu.mul_left_cancel
  rw [mul_zero,sum_comm,mul_sum]
  simp_rw [he]
  rw [sum_comm]
  exact hedge

theorem edge_reindex {R : Type*} [AddCommMonoid R] (F : ℕ → ℕ → ℕ → R) (hk : k ≠ 0) :
    (∑ x : Pt k, if x.b=x.d then F x.b x.a x.c else 0) =
      ∑ b ∈ k.divisors, ∑ a ∈ Ioo 0 (k/b), F b a (k/b-a) := by
  classical
  rw [← sum_filter,sum_sigma']
  have fact (x : Pt k) (h : x.b = x.d) : x.b ∣ k ∧ k/x.b=x.a+x.c := by
    have ee : k = x.b*(x.a+x.c) := x.deg.symm.trans (by rw [← h]; ring)
    exact ⟨⟨_,ee⟩,(congrArg (fun t => t/x.b) ee).trans (Nat.mul_div_cancel_left _ x.hb)⟩
  apply sum_bij (fun x _ => (⟨x.b,x.a⟩ : Sigma fun _ : ℕ => ℕ))
  · intro x hx
    have h := (mem_filter.mp hx).2
    refine mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨(fact x h).1,hk⟩,mem_Ioo.mpr ⟨x.ha,?_⟩⟩
    change x.a < k/x.b
    rw [(fact x h).2]
    have := x.hc
    omega
  · intro x hx y hy hxy
    have hx := (mem_filter.mp hx).2
    have hy := (mem_filter.mp hy).2
    have hb : x.b=y.b := congrArg Sigma.fst hxy
    have ha : x.a=y.a := congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.snd) hxy
    have hc := (fact x hx).2
    rw [hb,(fact y hy).2] at hc
    exact ext4 ha hb (by omega) (by omega)
  · intro z hz
    obtain ⟨b,a⟩ := z
    obtain ⟨hb,ha⟩ := mem_sigma.mp hz
    have ha' := mem_Ioo.mp ha
    have hd := Nat.dvd_of_mem_divisors hb
    have hd' := Nat.pos_of_mem_divisors hb
    let x : Pt k := ⟨a,b,k/b-a,b,ha'.1,hd',Nat.sub_pos_of_lt ha'.2,hd',by
      rw [← add_mul,Nat.add_sub_of_le ha'.2.le,Nat.div_mul_cancel hd]⟩
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · intro x hx
    change F x.b x.a x.c = F x.b x.a (k/x.b-x.a)
    rw [(fact x (mem_filter.mp hx).2).2]
    simp
end Pt

noncomputable def iw {q : ℕ} (x : ZMod q) : ZMod q := by
  classical
  exact if IsUnit x then x⁻¹ ^ 2 else 0

theorem mod_unit {p s a : ℕ} (hp : p.Prime) (hs : 0 < s) (h : ¬p ∣ a) :
    IsUnit (a : ZMod (p^s)) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).mpr h

theorem iw_neg {q : ℕ} (x : ZMod q) : iw (-x) = iw x := by
  classical
  by_cases h : IsUnit x
  · have hneg := h.neg
    rw [iw,if_pos hneg,iw,if_pos h]
    have hx := ZMod.mul_inv_of_unit x h
    have hn := ZMod.mul_inv_of_unit (-x) hneg
    have eq : (-x)⁻¹ = -x⁻¹ := h.mul_left_cancel (by linear_combination -hn + hx)
    rw [eq,neg_sq]
  · rw [iw,if_neg (fun h' => h (by simpa using h'.neg)),iw,if_neg h]

theorem iw_mul {q : ℕ} (b x : ZMod q) (h : IsUnit b) : b^2 * iw (b*x) = iw x := by
  classical
  by_cases hx : IsUnit x
  · rw [iw,if_pos (h.mul hx),iw,if_pos hx,← mul_pow]
    congr 1
    exact hx.mul_left_cancel (by
      linear_combination ZMod.mul_inv_of_unit (b*x) (h.mul hx) - ZMod.mul_inv_of_unit x hx)
  · rw [iw,if_neg (fun hh => hx (isUnit_of_mul_isUnit_right hh)),iw,if_neg hx,mul_zero]

theorem iw_all {p s : ℕ} [NeZero (p^s)] (hp : p.Prime) (hp5 : 5≤p) (hs : 0<s) : ∑ x : ZMod (p^s), iw x = 0 := by
  have hu (i : ℕ) (hi : 0 < i) (hil : i < p) : IsUnit (i : ZMod (p^s)) :=
    mod_unit hp hs (Nat.not_dvd_of_pos_of_lt hi hil)
  obtain ⟨b,hb⟩ := hu 2 (by omega) (by omega)
  let e : ZMod (p^s) ≃ ZMod (p^s) := ⟨fun x => b*x,fun x => ↑b⁻¹ * x,
    fun x => by simp [← mul_assoc], fun x => by simp [← mul_assoc]⟩
  have he := e.sum_comp iw
  change ∑ x, iw ((b:ZMod (p^s))*x) = _ at he
  have h := congrArg (fun x : ZMod (p^s) => (b:ZMod (p^s))^2 * x) he
  simp only [mul_sum,iw_mul _ _ b.isUnit] at h
  rw [← mul_sum,hb] at h
  let S : ZMod (p^s) := ∑ x, iw x
  change S = (2 : ZMod (p^s))^2 * S at h
  have h3 : IsUnit (3 : ZMod (p^s)) := hu 3 (by omega) (by omega)
  have hh : (3 : ZMod (p^s))*S = 3*0 := by linear_combination -h
  exact h3.mul_left_cancel hh

theorem fin_cast (n : ℕ) [NeZero n] (x : Fin n) : (ZMod.finEquiv n) x = (x.val : ZMod n) := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ n => exact (Fin.cast_val_eq_self x).symm

theorem iw_round {p s j : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hs : 0<s) :
    (∑ i ∈ range (p^s*j), iw (i : ZMod (p^s))) = 0 := by
  have : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,sum_range_add,ih,zero_add]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
    rw [← Fin.sum_univ_eq_sum_range,← iw_all hp hp5 hs,← (ZMod.finEquiv (p^s)).sum_comp (@iw (p^s))]
    exact sum_congr rfl (fun i _ => congrArg iw (fin_cast _ i).symm)

theorem iw_half {p s K : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hs : 0<s)
    (hK : K%2=1) (hq : p^s ∣ K) :
    (∑ a ∈ Ioo 0 K, if a%2=0 then iw (a : ZMod (p^s)) else 0) = 0 := by
  have : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h0 : (K : ZMod (p^s)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq
  have hfull : (∑ a ∈ Ioo 0 K, iw (a : ZMod (p^s))) = 0 := by
    have hr : Ioo 0 K = (range K).erase 0 := by ext a; simp; omega
    rw [hr,sum_erase_eq_sub (mem_range.mpr (by omega : 0<K))]
    obtain ⟨j,rfl⟩ := hq
    rw [iw_round hp hp5 hs]
    have hnu : ¬IsUnit (0 : ZMod (p^s)) := fun h =>
      ((ZMod.isUnit_natCast_iff_not_dvd_pow (a:=0) hp hs).mp (by simpa using h)) (dvd_zero p)
    simp [iw,hnu]
  have hpairs := sum_nbij' (fun a : ℕ => K-a) (fun a : ℕ => K-a)
    (s := Ioo 0 K) (t := Ioo 0 K)
    (f := fun a => if a%2=0 then iw (a : ZMod (p^s)) else 0)
    (g := fun a => if a%2=1 then iw (a : ZMod (p^s)) else 0)
    (by intro a ha; simp only [mem_Ioo] at *; omega)
    (by intro a ha; simp only [mem_Ioo] at *; omega)
    (by intro a ha; simp only [mem_Ioo] at *; omega)
    (by intro a ha; simp only [mem_Ioo] at *; omega)
    (by
      intro a ha
      have hh := (mem_Ioo.mp ha).2
      rw [Nat.cast_sub hh.le,h0,zero_sub,iw_neg]
      by_cases ha' : a%2=0
      · simp [ha',show (K-a)%2=1 by omega]
      · simp [ha',show (K-a)%2≠1 by omega])
  have hsplit : (∑ a ∈ Ioo 0 K, iw (a : ZMod (p^s))) =
      (∑ a ∈ Ioo 0 K, if a%2=0 then iw (a : ZMod (p^s)) else 0) +
      (∑ a ∈ Ioo 0 K, if a%2=1 then iw (a : ZMod (p^s)) else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    by_cases h : a%2=0
    · simp [h]
    · simp [show a%2=1 by omega]
  have h2 : IsUnit (2 : ZMod (p^s)) :=
    mod_unit (a:=2) hp hs (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  rw [← hpairs,← two_mul,hfull] at hsplit
  exact h2.mul_left_cancel (by simpa only [mul_zero] using hsplit.symm)

theorem iw_cast {p s t a : ℕ} (hp : p.Prime) (ht : 0 < t) (hst : t ≤ s) :
    ZMod.castHom (pow_dvd_pow p hst) (ZMod (p^t)) (iw (a : ZMod (p^s))) = iw (a : ZMod (p^t)) := by
  classical
  let f := ZMod.castHom (pow_dvd_pow p hst) (ZMod (p^t))
  change f (iw (a : ZMod (p^s))) = iw (a : ZMod (p^t))
  have hfs : f (a : ZMod (p^s)) = (a : ZMod (p^t)) := map_natCast f a
  have hs : 0 < s := by omega
  by_cases ha : p∣a
  · simp only [iw,if_neg (fun h => (ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).mp h ha),
      if_neg (fun h => (ZMod.isUnit_natCast_iff_not_dvd_pow hp ht).mp h ha),map_zero]
  · have h1 := mod_unit hp hs ha
    have h2 := mod_unit hp ht ha
    rw [iw,if_pos h1,iw,if_pos h2,map_pow]
    congr 1
    apply h2.mul_left_cancel
    have h3 := congrArg f (ZMod.mul_inv_of_unit _ h1)
    rw [map_mul,hfs,map_one] at h3
    rw [h3,ZMod.mul_inv_of_unit _ h2]

theorem mul_cast_zero {q g t : ℕ} (hq : q=g*t) {x : ZMod q}
    (hx : ZMod.castHom (show t∣q by rw [hq]; exact dvd_mul_left ..) (ZMod t) x = 0)
    (hq0 : q ≠ 0) : (g : ZMod q) * x = 0 := by
  have : NeZero q := ⟨hq0⟩
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast,ZMod.natCast_eq_zero_iff] at hx
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,hq]
  exact Nat.mul_dvd_mul_left g hx

theorem mul_iw_half {p s K b : ℕ} [Fact p.Prime] (hp5 : 5≤p) (_hs : 0<s)
    (hK : K%2=1) (hq : p^s ∣ b*K) (hb : 0<b) :
    (b : ZMod (p^s))^4 * (∑ a ∈ Ioo 0 K, if a%2=0 then iw (a : ZMod (p^s)) else 0) = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hdiv : p^s ∣ b
  · rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdiv]; simp
  let u := padicValNat p b
  have hu : u<s := by
    have hh := padicValNat_dvd_iff_le (p:=p) (n:=s) hb.ne'
    omega
  let t := s-u
  have ht : 0 < t := by dsimp [t]; omega
  have hut : u+t=s := by dsimp [t]; omega
  have hts : t ≤ s := by omega
  have hup : p^u ∣ b := (padicValNat_dvd_iff_le hb.ne').mpr le_rfl
  have hK0 : K ≠ 0 := by omega
  have hKt : p^t ∣ K := by
    have hqv := (padicValNat_dvd_iff_le (Nat.mul_ne_zero hb.ne' hK0)).mp hq
    rw [padicValNat.mul hb.ne' hK0] at hqv
    apply (padicValNat_dvd_iff_le hK0).mpr
    change u + padicValNat p K ≥ s at hqv
    omega
  have hpt : p^s = p^u*p^t := by rw [← pow_add,hut]
  let f := ZMod.castHom (pow_dvd_pow p hts) (ZMod (p^t))
  let S : ZMod (p^s) := ∑ a ∈ Ioo 0 K, if a%2=0 then iw (a : ZMod (p^s)) else 0
  have hf : f S = 0 := by
    dsimp only [S]
    rw [map_sum,← iw_half hp hp5 ht hK hKt]
    apply sum_congr rfl
    intro a ha
    split_ifs
    · exact iw_cast hp ht hts
    · exact map_zero f
  have hz := mul_cast_zero hpt hf (pow_ne_zero _ hp.ne_zero)
  change (b : ZMod (p^s))^4 * S = 0
  obtain ⟨v,hv⟩ := hup
  rw [hv,Nat.cast_mul]
  calc
    _ = ((p^u : ℕ) : ZMod (p^s))^3 * (v : ZMod (p^s))^4 * (((p^u : ℕ) : ZMod (p^s))* S) := by ring
    _ = _ := by rw [hz,mul_zero]

noncomputable def ie (s p b a c : ℕ) : ZMod (p^s) :=
  if (a+c)%2=1 then (b : ZMod (p^s))^4 * iw ((if a%2=0 then a else c : ℕ) : ZMod (p^s)) else 0

theorem boundary_pt {p s b a c : ℕ} (hp : p.Prime) (hs : 0 < s) (z : ZMod (p^s))
    (ha : (b : ZMod (p^s)) = z*c) (hc : (b : ZMod (p^s)) = -(z*a))
    (hv : ¬ (p∣a ∧ p∣c)) : z^4 * Pt.ht a c = ie s p b a c := by
  have hsum : z*((a : ZMod (p^s))+c) = 0 := by linear_combination -ha + hc
  have vanish {e f : ℕ} (he : p∣e) (hf : ¬p∣f) (h : e+f=a+c) : z=0 := by
    have hnot : ¬p∣a+c := fun hn => hf (Nat.dvd_add_iff_right he |>.mpr (h ▸ hn))
    have hu := mod_unit hp hs hnot
    have h0 : z*((a+c:ℕ):ZMod (p^s)) = 0 := by simpa only [Nat.cast_add] using hsum
    exact hu.mul_right_cancel (by simpa only [zero_mul] using h0)
  have eval (e : ℕ) (hu : ¬p∣e) (h : (z*(e:ZMod (p^s)))^4 = (b : ZMod (p^s))^4) :
      z^4*(e:ZMod (p^s))^2 = (b:ZMod (p^s))^4*iw (e:ZMod (p^s)) := by
    have hU := mod_unit hp hs hu
    rw [iw,if_pos hU,← h]
    have hinv := ZMod.mul_inv_of_unit _ hU
    calc
      _ = z^4*(e:ZMod (p^s))^2*((e:ZMod (p^s))*(e:ZMod (p^s))⁻¹)^2 := by rw [hinv]; ring
      _ = _ := by ring
  by_cases hpar : (a+c)%2=1
  · by_cases hpa : a%2=0
    · simp only [Pt.ht,ie,hpar,if_pos,hpa,show c%2=1 by omega]
      by_cases hda : p∣a
      · have hz := vanish hda (fun h => hv ⟨hda,h⟩) rfl
        simp [hz,show (b : ZMod (p^s)) = 0 by rw [ha,hz,zero_mul]]
      · apply eval a hda
        rw [hc]
        ring
    · simp only [Pt.ht,ie,hpar,if_pos,show a%2=1 by omega,show c%2≠1 by omega]
      by_cases hdc : p∣c
      · have hz := vanish hdc (fun h => hv ⟨h,hdc⟩) (Nat.add_comm ..)
        simp [hz,show (b : ZMod (p^s)) = 0 by rw [ha,hz,zero_mul]]
      · apply eval c hdc
        rw [ha]
  · rw [ie,if_neg hpar]
    by_cases ha' : a%2=1
    · simp only [Pt.ht,ha',show c%2=1 by omega,if_true]
      calc
        _ = z^2*(z*((a:ZMod (p^s))+c))^2 := by ring
        _ = _ := by simp [hsum]
    · simp [Pt.ht,ha',show c%2≠1 by omega]

theorem boundary_bucket {p s b K : ℕ} (H : K%2=1 → (b : ZMod (p^s))^4 *
      (∑ a ∈ Ioo 0 K, if a%2=0 then iw (a : ZMod (p^s)) else 0) = 0) :
    ∑ a ∈ Ioo 0 K, ie s p b a (K-a) = 0 := by
  have hh (a : ℕ) (ha : a ∈ Ioo 0 K) : a + (K-a) = K := Nat.add_sub_of_le (mem_Ioo.mp ha).2.le
  by_cases hK : K%2=1
  · have href := sum_nbij' (fun a : ℕ => K-a) (fun a : ℕ => K-a)
      (s := Ioo 0 K) (t := Ioo 0 K)
      (f := fun a => if a%2=0 then 0 else iw ((K-a:ℕ) : ZMod (p^s)))
      (g := fun a => if a%2=0 then iw (a : ZMod (p^s)) else 0)
      (by intro a ha; simp only [mem_Ioo] at *; omega)
      (by intro a ha; simp only [mem_Ioo] at *; omega)
      (by intro a ha; simp only [mem_Ioo] at *; omega)
      (by intro a ha; simp only [mem_Ioo] at *; omega)
      (by
        intro a ha
        have h := (mem_Ioo.mp ha).2
        by_cases ha' : a%2=0
        · simp [ha',show (K-a)%2≠0 by omega]
        · simp [ha',show (K-a)%2=0 by omega])
    calc
      _ = (b : ZMod (p^s))^4 * ((∑ a ∈ Ioo 0 K, if a%2=0 then iw (a : ZMod (p^s)) else 0) +
          (∑ a ∈ Ioo 0 K, if a%2=0 then 0 else iw ((K-a:ℕ) : ZMod (p^s)))) := by
        rw [← sum_add_distrib,mul_sum]
        apply sum_congr rfl
        intro a ha
        by_cases h : a%2=0 <;> simp [ie,hh a ha,hK,h]
      _ = 0 := by rw [href,mul_add,H hK,add_zero]
  · exact sum_eq_zero (fun a ha => by simp [ie,hh a ha,hK])

theorem edge_zero {p s k : ℕ} [Fact p.Prime] [NeZero (p^s)] (hp5 : 5≤p) (hs : 0<s)
    (hk0 : k ≠ 0) (hk : p^s ∣ k) : (∑ x : Pt k, ∑ z : ZMod (p^s), Pt.edge p z x) = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hx (x : Pt k) : (∑ z : ZMod (p^s), Pt.edge p z x) =
      if x.b=x.d then ie s p x.b x.a x.c else 0 := by
    by_cases hb : x.b=x.d
    · simp only [Pt.edge,if_pos hb]
      by_cases hv : x.tr.vis p
      · obtain ⟨z,hz,hu⟩ := Pt.align hp hs hk x.tr hv
        rw [sum_eq_single z]
        · rw [Pt.height,if_pos (show x.tr.ok p z from ⟨hv,hz⟩)]
          have ha : (x.b : ZMod (p^s)) = z*x.c := hz.1
          have hc : (x.d : ZMod (p^s)) = -(z*x.a) := hz.2
          rw [← hb] at hc
          exact boundary_pt hp hs z ha hc hv
        · intro y _ hy
          exact if_neg (fun h : x.tr.ok p y => hy (hu y h.2))
        · simp
      · have hv' : p∣x.a ∧ p∣x.c := by simpa [Pt.vis,Pt.tr] using hv
        simp only [Pt.height,Pt.ok,hv,false_and,if_false,sum_const_zero]
        have hnu : ¬ IsUnit ((if x.a%2=0 then x.a else x.c : ℕ) : ZMod (p^s)) := by
          intro h
          apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).mp h
          split_ifs <;> tauto
        simp only [ie,iw,if_neg hnu,mul_zero,ite_self]
    · simp [Pt.edge,hb]
  simp_rw [hx]
  rw [Pt.edge_reindex _ hk0]
  apply sum_eq_zero
  intro b hb
  apply boundary_bucket
  intro ho
  apply mul_iw_half hp5 hs ho _ (Nat.pos_of_mem_divisors hb)
  rwa [mul_comm,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hb)]

abbrev PS := PowerSeries ℚ
noncomputable def D (S : PS) : PS := X * derivative ℚ S
@[simp] theorem dcoeff (S : PS) (k : ℕ) : coeff k (D S) = k * coeff k S := by
  cases k with
  | zero => simp [D,coeff_zero_eq_constantCoeff]
  | succ k => simp [D,coeff_succ_X_mul,coeff_derivative,mul_comm]
theorem dmul (S T : PS) : D (S*T) = D S*T+S*D T := by
  simp only [D,Derivation.leibniz,smul_eq_mul]; ring
@[simp] theorem dsub (S T : PS) : D (S-T) = D S-D T := by simp [D,mul_sub]
@[simp] theorem dadd (S T : PS) : D (S+T) = D S+D T := by simp [D,mul_add]
@[simp] theorem done : D 1 = 0 := by simp [D]

noncomputable def L (f : ℕ → ℕ → ℚ) : PS := mk fun k => ∑ x ∈ k.divisorsAntidiagonal, f x.1 x.2
@[simp] theorem lcc (f : ℕ → ℕ → ℚ) : constantCoeff (L f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [L]
theorem dL (f : ℕ → ℕ → ℚ) : D (L f) = L (fun a b => (a:ℚ)*b*f a b) := by
  ext k
  rw [dcoeff]
  simp only [L,coeff_mk,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← (Nat.mem_divisorsAntidiagonal.mp hi).1,Nat.cast_mul]

noncomputable def w (p j a b : ℕ) : ℚ := if p ∣ b ∨ b%2≠1 then 0 else (a:ℚ)^(3-j)/(b:ℚ)^j
noncomputable def f (a b : ℕ) : ℚ := if b%2=1 then (a:ℚ)^3 else 0
noncomputable def v (p a b : ℕ) : ℚ := if p ∣ b ∧ b%2=1 then (a:ℚ)^3 else 0

theorem w_euler {p j : ℕ} (hj : 1 ≤ j) (hl : j < 3) : D (L (w p (j+1))) = L (w p j) := by
  rw [dL]
  congr 1
  funext a b
  unfold w
  split_ifs with h
  · ring
  · have hb : (b:ℚ)≠0 := by exact_mod_cast (fun hb : b=0 => h (Or.inl (hb ▸ dvd_zero p)))
    have he : 3-j = (3-(j+1))+1 := by omega
    rw [he,pow_succ (a:ℚ),pow_succ (b:ℚ)]
    field_simp

theorem w_split (p : ℕ) : D (L (w p 1)) + L (v p) = L f := by
  rw [dL]
  ext k
  simp only [L,map_add,coeff_mk,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hb : (i.2:ℚ)≠0 := by
    have h := Nat.mem_divisorsAntidiagonal.mp hi
    exact_mod_cast (fun h' => h.2 (by rw [← h.1,h',mul_zero]))
  by_cases ho : i.2%2=1 <;> by_cases hd : p ∣ i.2 <;> simp [w,v,f,ho,hd] ; field_simp

theorem L_dilate (p : ℕ) (hp : 0 < p) (g : ℕ → ℕ → ℚ) :
    (L g).subst (X^p : PS) = L (fun a b => if p∣b then g a (b/p) else 0) := by
  ext k
  rw [coeff_subst_X_pow hp.ne']
  simp only [L,coeff_mk,Algebra.algebraMap_self_apply,← sum_filter]
  by_cases hpk : p ∣ k
  · obtain ⟨u,rfl⟩ := hpk
    simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ hp]
    apply sum_nbij' (fun i => (i.1,p*i.2)) (fun i => (i.1,i.2/p))
    · intro i hi
      obtain ⟨h,hw⟩ := Nat.mem_divisorsAntidiagonal.mp hi
      exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by dsimp; rw [← h]; ring,
        Nat.mul_ne_zero hp.ne' hw⟩,dvd_mul_right ..⟩
    · intro i hi
      obtain ⟨h,hd⟩ := mem_filter.mp hi
      obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
      obtain ⟨w,hw⟩ := hd
      rw [hw] at he ⊢
      rw [Nat.mul_div_cancel_left _ hp]
      refine Nat.mem_divisorsAntidiagonal.mpr ⟨?_,by aesop⟩
      apply Nat.eq_of_mul_eq_mul_left hp
      simpa [mul_left_comm] using he
    · intro i _; simp [hp]
    · intro i hi
      exact Prod.ext rfl (Nat.mul_div_cancel' (mem_filter.mp hi).2)
    · intro i _; simp [hp]
  · rw [if_neg hpk,sum_eq_zero]
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact (hpk ((Nat.mem_divisorsAntidiagonal.mp ha).1 ▸ dvd_mul_of_dvd_right hb i.1)).elim

theorem f_dilate {p : ℕ} (hp : p.Prime) (hp5 : 5≤p) :
    (L f).subst (X^p : PS) = L (v p) := by
  rw [L_dilate p hp.pos]
  congr 1
  funext a b
  have hodd : p%2=1 := by have := hp.eq_two_or_odd; omega
  by_cases hb : p∣b
  · obtain ⟨j,rfl⟩ := hb
    rw [if_pos (dvd_mul_right ..),Nat.mul_div_cancel_left _ hp.pos]
    simp [v,f,Nat.mul_mod p j 2,hodd]
  · simp [v,hb]

theorem coeff_pair (f g : ℕ → ℕ → ℚ) (k : ℕ) :
    coeff k (L f * L g) = ∑ x : Pt k, f x.a x.b*g x.c x.d := by
  rw [← (Pt.index k).sum_comp (fun x => f x.a x.b*g x.c x.d)]
  rw [coeff_mul,Fintype.sum_sigma]
  simp only [L,coeff_mk]
  change _ = ∑ i : (antidiagonal k : Finset (ℕ × ℕ)), ∑ u :
    (i.val.1.divisorsAntidiagonal ×ˢ i.val.2.divisorsAntidiagonal : Finset _),
    f u.val.1.1 u.val.1.2 * g u.val.2.1 u.val.2.2
  have csum {α : Type} (S : Finset α) (g : α → ℚ) :
      (∑ x : S, g x.val) = ∑ x ∈ S, g x := sum_attach _ _
  rw [← csum (antidiagonal k : Finset (ℕ × ℕ))]
  apply sum_congr rfl
  intro i hi
  rw [csum _ (fun u : (ℕ × ℕ) × ℕ × ℕ => f u.1.1 u.1.2 * g u.2.1 u.2.2),sum_product,sum_mul]
  simp only [mul_sum]

variable {p k : ℕ}
def num (p : ℕ) (x : Pt k) : ℤ :=
  if x.b%2=1 ∧ x.d%2=1 then
    if p ∣ x.b then if p ∣ x.d then 0 else -(x.a : ℤ)^3*x.c
    else if p ∣ x.d then -(x.c : ℤ)^3*x.a else (x.a : ℤ)^2*x.c^2
  else 0

def den (p : ℕ) (x : Pt k) : ℕ :=
  if p ∣ x.b then if p ∣ x.d then 1 else x.d^2
  else if p ∣ x.d then x.b^2 else x.b*x.d

theorem den_unit (hp : p.Prime) (x : Pt k) : ¬p ∣ den p x := by
  unfold den
  split_ifs with b d d
  · exact hp.not_dvd_one
  · exact fun h => d (hp.dvd_of_dvd_pow h)
  · exact fun h => b (hp.dvd_of_dvd_pow h)
  · exact fun h => (hp.dvd_mul.mp h).elim b d

theorem num_rat (x : Pt k) :
    w p 1 x.a x.b * w p 1 x.c x.d - v p x.a x.b * w p 2 x.c x.d - w p 2 x.a x.b * v p x.c x.d =
      (num p x : ℚ) / (den p x : ℚ) := by
  by_cases h1 : x.b%2=1 <;> by_cases h2 : x.d%2=1 <;> by_cases h3 : p∣x.b <;> by_cases h4 : p∣x.d <;>
    simp [num,den,w,v,h1,h2,h3,h4,div_eq_mul_inv,mul_inv_rev] <;> ring

theorem num_mod (hp : p.Prime) {s : ℕ} (hs : 0<s) (x : Pt k) :
    (num p x : ZMod (p^s)) = (den p x : ZMod (p^s))*x.raw p s := by
  have unit (a : ℕ) (h : ¬ p ∣ a) := ZMod.mul_inv_of_unit _ (mod_unit hp hs h)
  by_cases odd : x.b%2=1 ∧ x.d%2=1
  · simp only [num,Pt.raw,if_pos odd]
    unfold den
    split_ifs with b d d
    · simp
    · push_cast
      linear_combination ((x.a : ZMod (p^s))^3*x.c) *
        (((x.d : ZMod (p^s))*(x.d : ZMod (p^s))⁻¹)+1) * unit x.d d
    · push_cast
      linear_combination ((x.c : ZMod (p^s))^3*x.a) *
        (((x.b : ZMod (p^s))*(x.b : ZMod (p^s))⁻¹)+1) * unit x.b b
    · push_cast
      linear_combination -((x.a : ZMod (p^s))^2*x.c^2) *
        (((x.d : ZMod (p^s))*(x.d : ZMod (p^s))⁻¹) * unit x.b b + unit x.d d)
  · simp [num,Pt.raw,odd]

noncomputable def form (p : ℕ) : PS := C (1/2 : ℚ) * (L (w p 1))^2 - L (v p)*L (w p 2)

theorem form_pair (p k : ℕ) : 2*coeff k (form p) = ∑ x : Pt k, (num p x : ℚ) / (den p x : ℚ) := by
  simp_rw [← num_rat]
  simp only [sum_sub_distrib,← coeff_pair,form,map_sub,coeff_C_mul,pow_two]
  rw [mul_comm (L (w p 2))]
  ring

section
variable [Fact p.Prime]
theorem primitive_bound (hp5 : 5≤p) (hk : k ≠ 0) : padicNorm p (coeff k (form p) / (k:ℚ)) ≤ 1 := by
  classical
  have hp : p.Prime := Fact.out
  let U : ℕ := ∏ x : Pt k, den p x
  have unitU : ¬p ∣ U := by
    have h (S : Finset (Pt k)) : ¬p ∣ ∏ x ∈ S, den p x := by
      induction S using Finset.induction_on with
      | empty => simpa using hp.not_dvd_one
      | @insert x S hx ih =>
        rw [prod_insert hx,hp.dvd_mul]
        exact not_or_intro (den_unit hp x) ih
    exact h _
  have divides (x : Pt k) : den p x ∣ U := dvd_prod_of_mem _ (mem_univ x)
  let Z : ℤ := ∑ x : Pt k, ((U / den p x : ℕ) : ℤ)*num p x
  have castU (x : Pt k) {R : Type} [CommRing R] :
      ((U / den p x : ℕ) : R) * (den p x : R) = (U : R) := by
    rw [← Nat.cast_mul,Nat.div_mul_cancel (divides x)]
  have ratZ : (Z : ℚ) = (U : ℚ) * (2 * coeff k (form p)) := by
    rw [form_pair,mul_sum]
    simp only [Z,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
    apply sum_congr rfl
    intro x hx
    have hden : (den p x : ℚ) ≠ 0 := by
      exact_mod_cast (fun hzero : den p x = 0 => den_unit hp x (hzero ▸ dvd_zero p))
    rw [← castU x (R := ℚ)]
    field_simp
  let s := padicValNat p k
  have divZ : (p:ℤ)^s ∣ Z := by
    by_cases hs : s=0
    · simp [hs]
    have hs' : 0<s := Nat.pos_of_ne_zero hs
    have hpow : p^s ∣ k := (padicValNat_dvd_iff_le hk).mpr le_rfl
    have : NeZero (p^s) := ⟨pow_ne_zero s hp.ne_zero⟩
    have er := Pt.sum_raw hp hs' hp5 hpow (edge_zero hp5 hs' hk hpow)
    have e : (Z : ZMod (p^s)) = 0 := by
      calc
        (Z : ZMod (p^s)) = ∑ x : Pt k, ((U : ℕ) : ZMod (p^s))*x.raw p s := by
          simp only [Z,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
          apply sum_congr rfl
          intro x hx
          rw [num_mod hp hs',← mul_assoc,castU]
        _ = _ := by rw [← mul_sum,er,mul_zero]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
  have hz := (padicNorm.dvd_iff_norm_le (p:=p) (n:=s) (z:=Z)).mp divZ
  have nk : padicNorm p (k:ℚ) = (p:ℚ)^(-(s:ℤ)) := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hk),padicValRat.of_nat]
  have hU := (padicNorm.nat_eq_one_iff (p:=p) U).mpr unitU
  have ht := (padicNorm.nat_eq_one_iff (p:=p) 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have he := congrArg (padicNorm p) ratZ
  simp only [padicNorm.mul,hU,one_mul,Nat.cast_ofNat] at he ht
  rw [ht,one_mul] at he
  have hp0 : (0:ℚ)<p := by exact_mod_cast hp.pos
  rw [padicNorm.div,nk,div_le_one (by positivity),← he]
  exact hz
end

noncomputable def oddPS : PS := mk fun b => if b%2=1 then 1 else 0
noncomputable def og (a : ℕ) : PS := oddPS.subst (X^a : PS)
theorem odd_id : (1-X^2)*oddPS = X := by
  ext k
  rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul']
  simp only [oddPS,coeff_mk,coeff_X]
  rcases k with _ | _ | k
  · norm_num
  · norm_num
  · simp [show k+2-2=k by omega,show 2≤k+2 by omega,show (k+2)%2=k%2 by omega]

theorem og_id {a : ℕ} (ha : a≠0) : (1-X^(2*a))*og a = X^a := by
  let hs := HasSubst.X_pow (R:=ℚ) ha
  have hx := congrArg (substAlgHom (R:=ℚ) (S:=ℚ) hs) odd_id
  simpa only [map_mul,map_sub,map_one,map_pow,coe_substAlgHom,subst_X hs,og,pow_mul,mul_comm 2 a] using hx

theorem og_coeff {a : ℕ} (ha : a≠0) (k : ℕ) :
    coeff k (og a) = if a∣k ∧ (k/a)%2=1 then 1 else 0 := by
  simp only [og,coeff_subst_X_pow ha,Algebra.algebraMap_self_apply,oddPS,coeff_mk]
  split_ifs <;> simp_all

theorem DX (a : ℕ) : D (X^a) = C (a:ℚ) * X^a := by
  ext k
  rw [dcoeff,coeff_C_mul,coeff_X_pow]
  split_ifs with h <;> simp [*]

theorem du_inv {u : PSˣ} {W : PS} (h : D u.val = W*u.val) : D u.inv = -W*u.inv := by
  apply u.isUnit.mul_right_cancel
  have hi : u.inv*u.val=1 := u.inv_val
  have e := congrArg D hi
  rw [dmul,done,h] at e
  exact (show D u.inv*u.val = -(W*(u.inv*u.val)) by linear_combination e).trans (by ring)

theorem du_pow {u : PSˣ} {W : PS} (h : D u.val = W*u.val) (n : ℕ) :
    D ((u^n).val) = C (n:ℚ)*W*(u^n).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Units.val_mul,dmul,ih,h]
    push_cast
    rw [map_add,map_one]
    ring

theorem du_zpow {u : PSˣ} {W : PS} (h : D u.val = W*u.val) (m : ℤ) :
    D ((u^m).val) = C (m:ℚ)*W*(u^m).val := by
  cases m with
  | ofNat n => simpa using du_pow h n
  | negSucc n =>
    have he := du_pow (u:=u⁻¹) (du_inv h) (n+1)
    rw [zpow_negSucc,← inv_pow]
    refine he.trans ?_
    simp [Int.cast_negSucc,map_neg,map_add,neg_mul,mul_neg]
    ring

theorem du_prod {ι : Type*} (s : Finset ι) (u : ι → PSˣ) (W : ι → PS)
    (h : ∀ i ∈ s, D (u i).val = W i * (u i).val) :
    D ((∏ i ∈ s,u i).val) = (∑ i ∈ s,W i) * (∏ i ∈ s,u i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha,Units.val_mul,dmul,h a (mem_insert_self ..),
      ih (fun i hi => h i (mem_insert_of_mem hi))]
    ring

noncomputable def iu (S : PowerSeries ℤ) (h : constantCoeff S = 1) : (PowerSeries ℤ)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (h.symm ▸ isUnit_one)).unit
@[simp] theorem iu_val (S : PowerSeries ℤ) (h : constantCoeff S = 1) : (iu S h).val = S := IsUnit.unit_spec _
noncomputable def emb : PowerSeries ℤ →+* PS := PowerSeries.map (Int.castRingHom ℚ)
noncomputable def up (i : ℕ) : PSˣ := Units.map emb.toMonoidHom
  (iu (1 + X^(i+1)) (by simp [pow_succ]))
noncomputable def dn (i : ℕ) : PSˣ := Units.map emb.toMonoidHom
  (iu (1 - X^(i+1)) (by simp [pow_succ]))
@[simp] theorem up_val (i : ℕ) : (up i).val = 1+X^(i+1) := by
  change emb (iu _ _).val = _
  simp [emb]
@[simp] theorem dn_val (i : ℕ) : (dn i).val = 1-X^(i+1) := by
  change emb (iu _ _).val = _
  simp [emb]

theorem inv_val (u : PSˣ) : (u⁻¹ : PSˣ).val = u.val⁻¹ := by
  apply u.isUnit.mul_right_cancel
  change u.inv * u.val = _
  rw [Units.inv_val]
  symm
  exact PowerSeries.inv_mul_cancel _ (u.val.isUnit_constantCoeff u.isUnit).ne_zero

theorem dq (i : ℕ) : D ((up i/dn i).val) =
    (C (2*((i+1:ℕ):ℚ))*og (i+1)) * (up i/dn i).val := by
  let a := i+1
  let S := (up i/dn i).val
  let v := dn i
  have hd : v.val=1-X^a := dn_val i
  have hs : S*v.val=(up i).val := by
    change ((up i/dn i * dn i):PSˣ).val = _
    simp [div_eq_mul_inv,mul_assoc]
  have h1 := congrArg D hs
  rw [dmul,up_val] at h1
  change D S*v.val+S*D v.val = D (1+X^a) at h1
  rw [hd,dsub,dadd,done,DX] at h1
  have h2 : S*v.val^2 = 1-X^(2*a) := by
    rw [pow_two,← mul_assoc,hs,hd,up_val]
    change (1+X^a)*(1-X^a) = _
    rw [mul_comm 2 a,pow_mul]
    ring
  change D S = (C (2*(a:ℚ))*og a)*S
  apply (v.isUnit.pow 2).mul_right_cancel
  have e : (C (2*(a:ℚ))*og a)*S*v.val^2 = C (2*(a:ℚ))*X^a := by
    rw [mul_assoc,h2,mul_assoc,mul_comm (og a),og_id (by omega)]
  rw [e]
  rw [← hd] at h1
  rw [up_val] at hs
  change S*v.val = 1+X^a at hs
  have ee : S*v.val + v.val = 2 := by rw [hs,hd]; ring
  have hC : (C (2*(a:ℚ)) : PS) = 2*C (a:ℚ) := by rw [map_mul,map_ofNat]
  rw [hC]
  linear_combination v.val*h1 + (C (a:ℚ)*X^a)*ee

noncomputable def A (m : ℤ) (n l : ℕ) : PSˣ :=
  Units.map emb.toMonoidHom (((range l).prod (fun i => (iu (1+X^(i+1)) (by simp [pow_succ]) / iu (1-X^(i+1)) (by simp [pow_succ]))^((i+1)^2)))^(m*(n:ℤ)))

noncomputable def fs (l : ℕ) : PS := ∑ i ∈ range l, C (((i+1:ℕ):ℚ)^3) * og (i+1)

theorem A_prod (m : ℤ) (n l : ℕ) : A m n l =
    ∏ i ∈ range l, ((up i/dn i)^((i+1)^2))^(m*(n:ℤ)) := by
  simp only [A,map_zpow,map_prod,Finset.prod_zpow,map_pow,map_div,up,dn]

def cv : PSˣ →* PS where
  toFun := Units.val
  map_one' := rfl
  map_mul' _ _ := rfl
@[simp] theorem cv_apply (x : PSˣ) : cv x = x.val := rfl

theorem A_val (m : ℤ) (n l : ℕ) : (A m n l).val = OMA.S_oeis_a206622.zpow (OMA.S_oeis_a206622.P l) (m*n) := by
  let U : PSˣ := ∏ i ∈ range l, (up i/dn i)^((i+1)^2)
  have hU : U.val = OMA.S_oeis_a206622.P l := by
    change cv (∏ i ∈ range l, (up i/dn i)^((i+1)^2)) = _
    simp only [OMA.S_oeis_a206622.P,map_prod,map_pow,div_eq_mul_inv,map_mul,cv_apply,
      inv_val,up_val,dn_val]
    apply prod_nbij' (fun i : ℕ => i+1) (fun i => i-1) <;> (intro i hi; simp only [mem_range,mem_Icc] at *; try omega)
  have hA : A m n l = U ^ (m*(n:ℤ)) := by
    simp only [A_prod,U,Finset.prod_zpow]
  rw [hA,← hU]
  generalize m*(n:ℤ) = e
  cases e with
  | ofNat e => simp [OMA.S_oeis_a206622.zpow]
  | negSucc e => simp [OMA.S_oeis_a206622.zpow,inv_val,zpow_negSucc,← inv_pow]

theorem A_diff (m : ℤ) (n l : ℕ) : D (A m n l).val =
    (C (2*(m:ℚ)*n) * fs l) * (A m n l).val := by
  rw [A_prod,fs,mul_sum]
  apply du_prod
  intro i hi
  rw [du_zpow (du_pow (dq i) _)]
  push_cast
  simp only [map_mul,map_pow,map_ofNat,map_add,map_one]
  ring

theorem A_cc (m : ℤ) (n l : ℕ) : constantCoeff (A m n l).val = 1 := by
  let f := Units.map (constantCoeff (R:=ℚ)).toMonoidHom
  have h (i : ℕ) : f (up i)=1 ∧ f (dn i)=1 := by
    constructor <;> apply Units.ext <;> change constantCoeff _ = (1:ℚ)
    · rw [up_val]; simp [pow_succ]
    · rw [dn_val]; simp [pow_succ]
  change (f (A m n l)).val = 1
  simp [A_prod,map_prod,map_zpow,map_pow,map_div,(h _).1,(h _).2]

def agr (l : ℕ) (A B : PS) : Prop := ∀ k ≤ l, coeff k A = coeff k B

theorem F_agree (l : ℕ) : agr l (fs l) (L f) := by
  intro k hk
  rw [fs,map_sum,L,coeff_mk,Nat.sum_divisorsAntidiagonal f]
  by_cases h0 : k=0
  · subst k
    simp only [Nat.divisors_zero,sum_empty]
    apply sum_eq_zero
    intro i hi
    rw [coeff_C_mul,og_coeff (by omega)]
    simp
  · have hImage : (∑ i ∈ range l, coeff k (C (((i+1:ℕ):ℚ)^3)*og (i+1))) =
        ∑ a ∈ (range l).image Nat.succ, coeff k (C ((a:ℚ)^3)*og a) := by
      symm
      apply sum_image
      intro i hi j hj hij
      exact Nat.succ.inj hij
    rw [hImage]
    have sub : k.divisors ⊆ (range l).image Nat.succ := by
      intro a ha
      have h1 := Nat.pos_of_mem_divisors ha
      have h2 := (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.dvd_of_mem_divisors ha)).trans hk
      exact mem_image.mpr ⟨a-1,mem_range.mpr (by omega),by omega⟩
    symm
    apply sum_subset_zero_on_sdiff sub
    · intro a ha
      have hna : ¬a ∣ k := fun h => (mem_sdiff.mp ha).2 (Nat.mem_divisors.mpr ⟨h,h0⟩)
      have hpos : a≠0 := by obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_sdiff.mp ha).1; omega
      rw [coeff_C_mul,og_coeff hpos]
      simp [hna]
    · intro a ha
      rw [coeff_C_mul,og_coeff (Nat.pos_of_mem_divisors ha).ne']
      simp only [Nat.dvd_of_mem_divisors ha,true_and,f]
      split_ifs <;> ring

theorem agr_mul {l : ℕ} {A B U V : PS} (h1 : agr l A B) (h2 : agr l U V) : agr l (A*U) (B*V) := by
  intro k hk
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro i hi
  have he := mem_antidiagonal.mp hi
  rw [h1 i.1 (by omega),h2 i.2 (by omega)]

theorem ode_agree {l : ℕ} {A B W : PS} (hA : agr l (D A) (W*A)) (hB : agr l (D B) (W*B))
    (hc : constantCoeff A=constantCoeff B) (hw : constantCoeff W=0) : agr l A B := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases h0 : k=0
    · simpa [h0,coeff_zero_eq_constantCoeff] using hc
    · have he := hA k hk
      have he' := hB k hk
      rw [dcoeff,coeff_mul] at he he'
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr h0 : (k:ℚ)≠0)
      rw [he,he']
      apply sum_congr rfl
      intro i hi
      have hd := mem_antidiagonal.mp hi
      by_cases hz : i.1=0
      · simp [hz,coeff_zero_eq_constantCoeff,hw]
      · rw [ih i.2 (by omega) (by omega)]

theorem A_ode (m : ℤ) (n l : ℕ) : agr l (D (A m n l).val) (C (2*(m:ℚ)*n)*L f*(A m n l).val) := by
  rw [A_diff]
  exact agr_mul (agr_mul (fun _ _ => rfl) (F_agree l)) (fun _ _ => rfl)

theorem d_dilate (S : PS) {p : ℕ} (hp : 0<p) :
    D (S.subst (X^p : PS)) = C (p:ℚ)*(D S).subst (X^p : PS) := by
  ext k
  simp only [dcoeff,coeff_C_mul,coeff_subst_X_pow hp.ne',Algebra.algebraMap_self_apply]
  by_cases h : p ∣ k
  · obtain ⟨w,rfl⟩ := h
    simp [Nat.mul_div_cancel_left _ hp]
    ring
  · simp [h]

theorem agr_dilate {p l : ℕ} (hp : 0<p) {S T : PS} (h : agr l S T) :
    agr (p*l) (S.subst (X^p : PS)) (T.subst (X^p : PS)) := by
  intro k hk
  simp only [coeff_subst_X_pow hp.ne',Algebra.algebraMap_self_apply]
  split_ifs <;> try rfl
  have hh := Nat.mul_comm p l
  exact h (k/p) ((Nat.div_le_iff_le_mul_add_pred hp).mpr (by omega))

theorem A_u (m : ℤ) (n : ℕ) : coeff n (A m n n).val = OMA.S_oeis_a206622.u m n := by
  rw [A_val] ; rfl

theorem u_int (m : ℤ) (n : ℕ) : ∃ a : ℤ, OMA.S_oeis_a206622.u m n = (a : ℚ) := by
  rw [← A_u]
  change ∃ a : ℤ, coeff n (emb _) = (a : ℚ)
  rw [emb,coeff_map]
  exact ⟨_,rfl⟩

noncomputable def es (t : ℚ) : PS := mk fun j => t^j / j.factorial

theorem d_es (t : ℚ) : derivative ℚ (es t) = C t * es t := by
  ext k
  simp only [es,coeff_derivative,coeff_C_mul,coeff_mk,Nat.factorial_succ,Nat.cast_mul,pow_succ,Nat.cast_succ]
  field_simp

theorem d_expc (t : ℚ) {H : PS} (hs : HasSubst H) :
    D ((es t).subst H) = C t * D H * (es t).subst H := by
  rw [D,derivative_subst hs,d_es,subst_mul hs,subst_C]
  change X * ((C t : PS) * (es t).subst H * derivative ℚ H) = C t * (X * derivative ℚ H) * _
  ring

theorem expc_const (t : ℚ) {H : PS} (h : constantCoeff H = 0) : constantCoeff ((es t).subst H) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_subst' (.of_constantCoeff_zero' h),finsum_eq_single _ 0]
  · simp [es,coeff_mk,coeff_one]
  · intro j hj
    simp [coeff_zero_eq_constantCoeff,h,zero_pow hj]

theorem comparison {p M : ℕ} (hp : p.Prime) (hp5 : 5≤p) (m : ℤ) :
    let t : ℚ := 2*(m:ℚ)*(p*M:ℕ)
    let B := (A m M M).val.subst (X^p : PS)
    let H := L (w p 1)
    agr (p*M) (D B) (C t * L (v p) * B) ∧
    agr (p*M) (A m (p*M) (p*M)).val (B*(es t).subst H) := by
  dsimp only
  let N := p*M
  let t : ℚ := 2*(m:ℚ)*(N:ℕ)
  let B := (A m M M).val.subst (X^p : PS)
  let H := L (w p 1)
  let E := (es t).subst H
  let hs := HasSubst.X_pow (R:=ℚ) hp.ne_zero
  have hB : agr N (D B) (C t * L (v p) * B) := by
    dsimp only [B]
    rw [d_dilate _ hp.pos]
    have he := agr_dilate hp.pos (A_ode m M M)
    rw [subst_mul hs,subst_mul hs,subst_C,f_dilate hp hp5] at he
    have eq : C t * L (v p) * B = C (p:ℚ) * ((C (2*(m:ℚ)*M) * L (v p)) * B) := by
      have h : t = (p:ℚ)*(2*(m:ℚ)*M) := by dsimp [t,N]; push_cast; ring
      rw [h,map_mul]
      ring
    rw [eq]
    exact agr_mul (fun _ _ => rfl) he
  refine ⟨hB,?_⟩
  have hBE : agr N (D (B*E)) (C t*L f*(B*E)) := by
    rw [dmul]
    have hpE : D E = C t*D H*E := d_expc t (.of_constantCoeff_zero' (lcc _))
    rw [hpE]
    have eq : C t * L f * (B*E) = C t*L (v p)*B*E + B*(C t*D H*E) := by
      rw [← w_split p]
      change C t * (D H + L (v p)) * (B*E) = _
      ring
    rw [eq]
    intro k hk
    rw [map_add,map_add,agr_mul hB (fun _ _ => rfl) k hk]
  apply ode_agree (A_ode m N N) hBE
  · rw [A_cc,map_mul,expc_const t (lcc _)]
    dsimp only [B]
    rw [constantCoeff_subst_X_pow hp.ne_zero,A_cc,mul_one] ; rfl
  · simp

def good (p r : ℕ) (x : ℚ) : Prop := padicNorm p x ≤ (p : ℚ)⁻¹ ^ r
def bd (p r : ℕ) (S : PS) : Prop := ∀ k, good p r (coeff k S)

section
variable [Fact p.Prime]
theorem gadd {r : ℕ} {x y : ℚ} (hx : good p r x) (hy : good p r y) : good p r (x+y) :=
  padicNorm.nonarchimedean.trans (max_le hx hy)
theorem gsub {r : ℕ} {x y : ℚ} (hx : good p r x) (hy : good p r y) : good p r (x-y) :=
  padicNorm.sub.trans (max_le hx hy)
theorem gmul {r s : ℕ} {x y : ℚ} (hx : good p r x) (hy : good p s y) : good p (r+s) (x*y) := by
  unfold good at *
  rw [padicNorm.mul,pow_add]
  exact mul_le_mul hx hy (padicNorm.nonneg _) (by positivity)
theorem gint {r : ℕ} {z : ℤ} : good p r z ↔ (p:ℤ)^r ∣ z := by
  simpa [good,zpow_neg,inv_pow] using (padicNorm.dvd_iff_norm_le (p:=p) (n:=r) (z:=z)).symm

theorem bmul {r s : ℕ} {S T : PS} (hS : bd p r S) (hT : bd p s T) : bd p (r+s) (S*T) := by
  intro k
  rw [coeff_mul]
  exact padicNorm.sum_le' (fun i _ => gmul (hS i.1) (hT i.2)) (by positivity)
theorem bpow {S : PS} (h : bd p 0 S) (k : ℕ) : bd p 0 (S^k) := by
  induction k with
  | zero => intro n; simp only [pow_zero,coeff_one,good]; split <;> simp
  | succ k ih => simpa only [pow_succ] using bmul ih h

theorem bsubst {r : ℕ} {S H : PS} (hS : bd p r S) (hH : bd p 0 H) (hs : HasSubst H) : bd p r (S.subst H) := by
  intro k
  rw [coeff_subst' hs]
  classical
  let f := fun j : ℕ => coeff j S • coeff k (H^j)
  have hf : f.HasFiniteSupport := coeff_subst_finite' hs S k
  change good p r (∑ᶠ j, f j)
  rw [finsum_eq_sum_of_support_subset f (s := hf.toFinset) (fun _ h => hf.mem_toFinset.mpr h)]
  exact padicNorm.sum_le' (fun j _ => by simpa only [f,good,smul_eq_mul,Nat.add_zero] using gmul (hS j) (bpow hH j k)) (by positivity)

theorem factloss {r j : ℕ} (hp : 5≤p) (hj : 3≤j) (hr : 0<r) : 3*r + padicValNat p j.factorial ≤ j*r := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := j) (by omega)
  have h4 : 4 * padicValNat p j.factorial ≤ (p-1)*padicValNat p j.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  have hsmall : padicValNat p j.factorial ≤ j-3 := by omega
  have hh := Nat.mul_le_mul_left (j-3) (show 1 ≤ r by omega)
  have heq : j*r = 3*r + (j-3)*r := by rw [← Nat.add_mul]; congr 1; omega
  omega

theorem gpow {r : ℕ} {t : ℚ} (ht : good p r t) (j : ℕ) : good p (j*r) (t^j) := by
  induction j with
  | zero => simp [good]
  | succ j ih => simpa [Nat.succ_mul,pow_succ] using gmul ih ht

theorem gtail {j r : ℕ} {t : ℚ} (hp : 5≤p) (hr : 0<r) (hj : 3≤j) (ht : good p r t) :
    good p (3*r) (t^j / j.factorial) := by
  have pp : p.Prime := Fact.out
  have hp0 : (0 : ℚ) < p := by exact_mod_cast pp.pos
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast pp.one_le
  have hle := factloss hp hj hr
  have hf : padicNorm p (j.factorial : ℚ) = (p : ℚ)⁻¹ ^ (padicValNat p j.factorial) := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast Nat.factorial_ne_zero j),
      padicValRat.of_nat,zpow_neg,zpow_natCast,inv_pow]
  unfold good
  rw [padicNorm.div,hf,div_le_iff₀ (by positivity),← pow_add]
  exact (gpow ht j).trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1) hle)

noncomputable def quad (t : ℚ) (H : PS) : PS := 1 + C t * H + C (t^2/2) * H^2

theorem etail {r : ℕ} {t : ℚ} (hp : 5≤p) (hr : 0<r) (ht : good p r t) :
    bd p (3*r) (es t - quad t X) := by
  intro j
  simp only [es,quad,map_sub,map_add,coeff_mk,coeff_C_mul,coeff_one]
  rcases j with _ | j
  · simp [good]
  rcases j with _ | j
  · simp [good]
  rcases j with _ | j
  · norm_num [good,coeff_X_pow,coeff_X,Nat.factorial,pow_succ]
  · simpa [coeff_X,coeff_X_pow,Nat.succ_eq_add_one] using gtail (t:=t) hp hr (j:=j+3) (by omega) ht

theorem quad_sub (t : ℚ) {H : PS} (hs : HasSubst H) : (quad t X).subst H = quad t H := by
  simp only [quad,subst_add hs,subst_mul hs,subst_pow hs,subst_X hs,subst_C]
  rw [← coe_substAlgHom hs,map_one] ; rfl

theorem iCoeff (B V U : PS) (t : ℚ) (n : ℕ) (hd : agr n (D B) (C t * V * B)) :
    coeff n (B*D U) = n*coeff n (B*U) - t*coeff n (B*V*U) := by
  have h := congrArg (coeff n) (dmul B U)
  have he := agr_mul hd (show agr n U U from fun _ _ => rfl) n le_rfl
  rw [dcoeff,map_add,he,show C t * V * B * U = C t * (B*V*U) by ring,coeff_C_mul] at h
  linarith

theorem iBound {B V U : PS} {t : ℚ} {n r : ℕ}
    (hb : bd p 0 B) (hv : bd p 0 V) (hu : bd p 0 U)
    (hn : good p r n) (ht : good p r t) (hd : agr n (D B) (C t * V * B)) : good p r (coeff n (B*D U)) := by
  rw [iCoeff B V U t n hd]
  exact gsub (by simpa using gmul hn (bmul hb hu n)) (by simpa using gmul ht (bmul (bmul hb hv) hu n))

theorem quad_bound {B V H G J K : PS} {t : ℚ} {n r : ℕ}
    (hb : bd p 0 B) (hv : bd p 0 V) (hj : bd p 0 J) (hk : bd p 0 K)
    (hn : good p r n) (ht : good p r t) (hd : agr n (D B) (C t * V * B))
    (hh : D G = H) (hg : D J = G) (he : D K = C (1/2:ℚ)*H^2 - V*G) :
    good p (3*r) (t*coeff n (B*H) + t^2/2 * coeff n (B*H^2)) := by
  have h1 := iCoeff B V G t n hd
  rw [hh] at h1
  have h2 := iBound hb hv hj hn ht hd
  rw [hg] at h2
  have h3 := iBound hb hv hk hn ht hd
  have id : B * D K = C (1/2:ℚ)*(B*H^2) - B*V*G := by rw [he]; ring
  rw [id,map_sub,coeff_C_mul] at h3
  have h4 := gadd (gmul (gmul ht hn) h2) (gmul (gmul ht ht) h3)
  rw [show r+r+r=3*r by omega] at h4
  convert h4 using 1
  rw [h1]
  ring

theorem reduce {B V H G J K : PS} {t : ℚ} {n r : ℕ}
    (hp : 5≤p) (hr : 0<r) (hs : HasSubst H)
    (hb : bd p 0 B) (hv : bd p 0 V) (hH : bd p 0 H) (hj : bd p 0 J) (hk : bd p 0 K)
    (hn : good p r n) (ht : good p r t) (hd : agr n (D B) (C t * V * B))
    (hh : D G = H) (hg : D J = G) (he : D K = C (1/2:ℚ)*H^2 - V*G) :
    good p (3*r) (coeff n (B*(es t).subst H) - coeff n B) := by
  have hrem := bsubst (etail hp hr ht) hH hs
  rw [subst_sub hs,quad_sub t hs] at hrem
  have h1 := bmul hb hrem n
  rw [zero_add,mul_sub,map_sub] at h1
  have hq := quad_bound hb hv hj hk hn ht hd hh hg he
  have heq : B * quad t H = B + C t*(B*H) + C (t^2/2)*(B*H^2) := by unfold quad; ring
  rw [heq,map_add,map_add,coeff_C_mul,coeff_C_mul] at h1
  convert gadd h1 hq using 1
  ring

theorem A_int (m : ℤ) (n l : ℕ) : bd p 0 (A m n l).val := by
  intro k
  change good p 0 (coeff k (emb _))
  rw [emb,coeff_map]
  exact gint.mpr (by simp)

theorem L_bound {g : ℕ → ℕ → ℚ} (hg : ∀ a b, good p 0 (g a b)) : bd p 0 (L g) := by
  intro k
  rw [L,coeff_mk]
  exact padicNorm.sum_le' (fun i _ => hg i.1 i.2) (by positivity)

theorem w_bound (j : ℕ) : bd p 0 (L (w p j)) := by
  have hp : p.Prime := Fact.out
  apply L_bound
  intro a b
  unfold w
  split_ifs with h
  · simp [good]
  · have hpb : ¬p ∣ b^j := fun hh => h (Or.inl (hp.dvd_of_dvd_pow hh))
    have hu := (padicNorm.nat_eq_one_iff (p:=p) _).mpr hpb
    rw [good,pow_zero,← Nat.cast_pow,← Nat.cast_pow,padicNorm.div,hu,div_one]
    exact padicNorm.of_nat _

theorem v_bound : bd p 0 (L (v p)) := by
  apply L_bound
  intro a b
  unfold v
  split_ifs
  · rw [good,pow_zero,← Nat.cast_pow]
    exact padicNorm.of_nat _
  · simp [good]

theorem form_primitive (hp5 : 5≤p) : ∃ K, bd p 0 K ∧ D K = form p := by
  let K : PS := mk fun k => coeff k (form p) / (k:ℚ)
  refine ⟨K,?_,?_⟩
  · intro k
    rw [good,pow_zero]
    simp only [K,coeff_mk]
    by_cases h : k=0
    · simp [h]
    · exact primitive_bound hp5 h
  · ext k
    rw [dcoeff]
    simp only [K,coeff_mk]
    by_cases h : k=0
    · subst k
      simp [form,coeff_zero_eq_constantCoeff]
    · have hn : (k:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h
      field_simp

theorem level {M r : ℕ} (hp5 : 5≤p) (hr : 0<r) (hn : p^r ∣ p*M) (m : ℤ) :
    good p (3*r) (OMA.S_oeis_a206622.u m (p*M) - OMA.S_oeis_a206622.u m M) := by
  have hp : p.Prime := Fact.out
  let N := p*M
  let t : ℚ := 2*(m:ℚ)*(N:ℕ)
  let B := (A m M M).val.subst (X^p : PS)
  let H := L (w p 1)
  have hN : good p r (N:ℚ) := by
    convert (gint (p:=p) (z:=(N:ℤ)) (r:=r)).mpr (by exact_mod_cast hn) using 1; norm_cast
  have ht : good p r t := by
    have hm : good p 0 ((2*m:ℤ):ℚ) := gint.mpr (by simp)
    simpa [t,Int.cast_mul] using gmul hm hN
  have hb : bd p 0 B := by
    intro k
    simp only [B,coeff_subst_X_pow hp.ne_zero,Algebra.algebraMap_self_apply]
    split_ifs
    · exact A_int m M M _
    · simp [good]
  obtain ⟨K,hK,hdK⟩ := form_primitive hp5
  rcases comparison (M:=M) hp hp5 m with ⟨hB,cmp⟩
  have h := reduce (n:=N) (t:=t) hp5 hr (.of_constantCoeff_zero' (lcc (w p 1)))
    hb v_bound (w_bound 1) (w_bound 3) hK hN ht hB
    (w_euler (j:=1) (by decide) (by decide)) (w_euler (j:=2) (by decide) (by decide)) hdK
  have hlow : coeff N B = OMA.S_oeis_a206622.u m M := by
    simp only [N,B,coeff_subst_X_pow hp.ne_zero,dvd_mul_right,if_true,Nat.mul_div_cancel_left _ hp.pos,
      Algebra.algebraMap_self_apply,A_u]
  change good p (3*r) (coeff (p*M) (B*(es t).subst H) - coeff N B) at h
  rw [← cmp (p*M) le_rfl,hlow,A_u] at h
  exact h

theorem toCong {a b : ℕ} (m : ℤ) {r : ℕ}
    (h : good p r (OMA.S_oeis_a206622.u m a - OMA.S_oeis_a206622.u m b)) :
    ∃ z : ℤ, OMA.S_oeis_a206622.u m a - OMA.S_oeis_a206622.u m b = (p:ℚ)^r * z := by
  obtain ⟨x,hx⟩ := u_int m a
  obtain ⟨y,hy⟩ := u_int m b
  rw [hx,hy,← Int.cast_sub] at h ⊢
  obtain ⟨z,hz⟩ := gint.mp h
  exact ⟨z,by exact_mod_cast hz⟩
end
end OA206622

theorem OMA.solution : type_of% @OMA.S_oeis_a206622.main := by
  intro m p hp hp5 n hn r hr
  have : Fact p.Prime := ⟨hp⟩
  cases r with
  | zero => omega
  | succ r =>
    have hh : n*p^(r+1) = p*(n*p^r) := by rw [pow_succ]; ac_rfl
    rw [hh,Nat.succ_sub_one]
    apply OA206622.toCong
    exact OA206622.level hp5 hr (hh ▸ dvd_mul_left ..) m
