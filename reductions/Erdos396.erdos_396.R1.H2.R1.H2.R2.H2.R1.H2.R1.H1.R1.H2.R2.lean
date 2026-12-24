import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Prime factors in 18 consecutive integers. Each shifted integer x carries its own
prime cutoffs 8x < p³ and p² ≤ x. Two dyadic bands contain all discrepancies from the
common prime box. Positive upper natural density of the resulting fixed pattern
implies the assigned correlation estimate. -/
-- Credit: @romius

open Finset
open scoped Classical
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2
theorem sixth_grid_prefix (a : ℕ→Prop) [DecidablePred a] {D : ℕ}
    (dense : ∀L : ℕ,∃y ≥ L,y ≤ D*((range y).filter a).card)
    {H L : ℕ} (hH : 0<H) (hL : 2 ≤ L) :
    ∃u ≥ L,(H*u)^6 ≤ (64*D)*((range ((H*u)^6)).filter a).card := by
  classical
  obtain ⟨y,yl,good⟩ := dense ((H*L)^6+1)
  have haveU : ∃v : ℕ,y ≤ (H*v)^6 := by
    refine ⟨y+1,?_⟩
    have hu := Nat.mul_le_mul_right (y+1) (show 1 ≤ H by omega)
    have base : y ≤ H*(y+1) := by simp only [one_mul] at hu; omega
    exact base.trans (by simpa using Nat.pow_le_pow_right (Nat.mul_pos hH (Nat.succ_pos y)) (show 1 ≤ 6 by decide))
  let u := Nat.find haveU
  have yu : y ≤ (H*u)^6 := Nat.find_spec haveU
  have uL : L ≤ u := by
    by_contra! small
    have back := Nat.pow_le_pow_left (Nat.mul_le_mul_left H small.le) 6
    omega
  let v := u-1
  have prev : (H*v)^6 < y := lt_of_not_ge (Nat.find_min haveU (show v<u by dsimp [v]; omega))
  have twice : u ≤ 2*v := by dsimp [v]; omega
  have span : (H*u)^6 ≤ 64*(H*v)^6 := calc
    _ ≤ (H*(2*v))^6 := Nat.pow_le_pow_left (Nat.mul_le_mul_left H twice) 6
    _ = _ := by ring
  have sub : (range y).filter a ⊆ (range ((H*u)^6)).filter a := by
    intro i hi
    obtain ⟨ir,ia⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp ir).trans_le yu),ia⟩
  have ycount := good.trans (Nat.mul_le_mul_left D (card_le_card sub))
  refine ⟨u,uL,?_⟩
  calc
    _ ≤ 64*y := span.trans (Nat.mul_le_mul_left 64 prev.le)
    _ ≤ 64*(D*((range ((H*u)^6)).filter a).card) := Nat.mul_le_mul_left 64 ycount
    _ = _ := by ring

theorem grid_step {j : ℕ} (large : 16 ≤ j) : (j+1)^6 ≤ 2*j^6 := by
  have grow := Nat.pow_le_pow_left (show 16*(j+1) ≤ 17*j by omega) 6
  simp only [mul_pow] at grow
  norm_num at grow
  omega

theorem grid_covers {u H m : ℕ} (big : 17 ≤ H) (lo : (16*u)^6 ≤ m) (hi : m < (H*u)^6) :
    ∃j∈Ico 16 H,m∈Ico ((j*u)^6) (2*(j*u)^6) := by
  classical
  let J := (Icc 16 H).filter (fun j => (j*u)^6 ≤ m)
  have ne : J.Nonempty := ⟨16,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,lo⟩⟩
  let j := J.max' ne
  have jm : j∈J := max'_mem ..
  obtain ⟨win,jlo⟩ := mem_filter.mp jm
  obtain ⟨j16,jH⟩ := mem_Icc.mp win
  have strict : j < H := by
    by_contra! eq
    have same : j=H := by omega
    rw [same] at jlo
    omega
  have after : m < ((j+1)*u)^6 := by
    by_contra! below
    have jm' : j+1∈J := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,below⟩
    have mx : j+1 ≤ j := le_max' J _ jm'
    omega
  have gap : ((j+1)*u)^6 ≤ 2*(j*u)^6 := by
    rw [mul_pow,mul_pow]
    have t := Nat.mul_le_mul_right (u^6) (grid_step j16)
    simpa only [mul_assoc] using t
  exact ⟨j,mem_Ico.mpr ⟨j16,strict⟩,mem_Ico.mpr ⟨jlo,after.trans_le gap⟩⟩

theorem window_density (a : ℕ→Prop) [DecidablePred a]
    (dense : ∃ D : ℕ,∀L : ℕ,∃y ≥ L,y ≤ D*((range y).filter a).card) :
    ∃ C : ℕ,∀L : ℕ,∃t ≥ L,t^6 ≤ C*((Ico (t^6) (2*t^6)).filter a).card := by
  classical
  obtain ⟨D,dh⟩ := dense
  let E := 64*D+1
  let H := 32*E
  have ep : 0<E := Nat.succ_pos _
  have big : 17 ≤ H := by dsimp [H,E]; omega
  refine ⟨2*E*H,?_⟩
  intro L
  obtain ⟨u,ul,pref⟩ := sixth_grid_prefix a dh (H:=H) (L:=max 2 L) (by omega) (by omega)
  let N := (H*u)^6
  let J := Ico 16 H
  let W (j : ℕ) := (Ico ((j*u)^6) (2*(j*u)^6)).filter a
  have nj : J.Nonempty := ⟨16,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨j,jm,peak⟩ := exists_max_image J (fun z => (W z).card) nj
  have cover : (range N).filter a ⊆ range ((16*u)^6) ∪ J.biUnion W := by
    intro x hx
    obtain ⟨xn,xa⟩ := mem_filter.mp hx
    by_cases low : x < (16*u)^6
    · exact mem_union_left _ (mem_range.mpr low)
    obtain ⟨z,zw,xz⟩ := grid_covers big (le_of_not_gt low) (mem_range.mp xn)
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,zw,mem_filter.mpr ⟨xz,xa⟩⟩)
  have sumsize : (J.biUnion W).card ≤ H*(W j).card := calc
    _ ≤ ∑z∈J,(W z).card := card_biUnion_le
    _ ≤ ∑_z∈J,(W j).card := sum_le_sum peak
    _ ≤ H*(W j).card := by
      have jc : J.card ≤ H := by rw [show J.card=H-16 from Nat.card_Ico ..]; exact Nat.sub_le ..
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using Nat.mul_le_mul_right (W j).card jc
  have count : ((range N).filter a).card ≤ (16*u)^6+H*(W j).card := by
    have le := (card_le_card cover).trans (card_union_le ..)
    rw [card_range] at le
    omega
  have base : 2*E*(16*u)^6 ≤ N := calc
    _ ≤ (2*E)^6*(16*u)^6 := Nat.mul_le_mul_right _ (by
      simpa using Nat.pow_le_pow_right (show 0<2*E by omega) (show 1 ≤ 6 by decide))
    _ = N := by dsimp [N,H]; ring
  have hpref : N ≤ E*((range N).filter a).card :=
    pref.trans (Nat.mul_le_mul_right _ (by dsimp [E]; omega))
  have mass := hpref.trans (Nat.mul_le_mul_left E count)
  have jH := (mem_Ico.mp jm).2
  have j16 := (mem_Ico.mp jm).1
  have step := Nat.pow_le_pow_left (Nat.mul_le_mul_right u jH.le) 6
  change (j*u)^6 ≤ N at step
  have up := Nat.mul_le_mul_right u (show 1 ≤ j by omega)
  simp only [one_mul] at up
  refine ⟨j*u,by omega,?_⟩
  change (j*u)^6 ≤ 2*E*H*(W j).card
  nlinarith only [mass,base,step]

theorem wide_prime_band (c : ℕ) {Y h : ℕ} (hy : 2^h ≤ Y) :
    h*((Ioc Y (c*Y)).filter Nat.Prime).card ≤ (2*c)*Y := by
  let P := (Ioc Y (c*Y)).filter Nat.Prime
  have sub : P⊆(range (c*Y+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨win,prime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Ioc.mp win).2; omega),prime⟩
  have divides := prod_dvd_prod_of_subset _ _ id sub
  change (∏p∈P,p) ∣ primorial (c*Y) at divides
  have small : (2^h)^P.card ≤ ∏p∈P,p := calc
    _ = ∏_p∈P,2^h := by simp
    _ ≤ _ := prod_le_prod' (fun p hp => hy.trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
  have large := (Nat.le_of_dvd (primorial_pos _) divides).trans (primorial_le_four_pow _)
  have powers := small.trans large
  rw [←pow_mul,show 4^(c*Y)=2^((2*c)*Y) by
    change ((2:ℕ)^2)^(c*Y) = 2^((2*c)*Y)
    rw [←pow_mul,show 2*(c*Y)=(2*c)*Y by ring]] at powers
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 powers

theorem prime_band {Y h : ℕ} (hy : 2^h ≤ Y) :
    h*((Ioc Y (2*Y)).filter Nat.Prime).card ≤ 4*Y := by
  simpa using wide_prime_band 2 hy

theorem band_centers {X Y h : ℕ} (big : 18 ≤ X) (ypos : 0<Y) (ymax : Y ≤ X) (hy : 2^h ≤ Y) :
    let P := (Ioc Y (2*Y)).filter Nat.Prime
    let Z := (Ico X (2*X)).filter fun m => ∃i : Fin 18,∃p∈P,p∣m-8+i.val
    h*Z.card ≤ 288*X := by
  classical
  intro P Z
  let F (i : Fin 18) (p : ℕ) := (Ico X (2*X)).filter fun m => p∣m-8+i.val
  let M := 3*X/Y+1
  have each (i : Fin 18) (p : ℕ) (hp : p∈P) : (F i p).card ≤ M := by
    have py := (mem_Ioc.mp (mem_filter.mp hp).1).1
    rw [← card_range M]
    apply card_le_card_of_injOn (fun z : ℕ => (z-8+i.val)/p)
    · intro z hz
      obtain ⟨zw,_⟩ := mem_filter.mp hz
      obtain ⟨lo,hi⟩ := mem_Ico.mp zw
      have ihi := i.isLt
      have top : z-8+i.val ≤ 3*X := by omega
      apply mem_range.mpr
      change (z-8+i.val)/p < 3*X/Y+1
      exact Nat.lt_succ_of_le ((Nat.div_le_div_right top).trans (Nat.div_le_div_left py.le ypos))
    · intro a ha b hb eq
      obtain ⟨aw,ad⟩ := mem_filter.mp ha
      obtain ⟨bw,bd⟩ := mem_filter.mp hb
      have h1 := Nat.div_mul_cancel ad
      have h2 := Nat.div_mul_cancel bd
      change (a-8+i.val)/p=(b-8+i.val)/p at eq
      rw [eq] at h1
      have la := (mem_Ico.mp aw).1
      have lb := (mem_Ico.mp bw).1
      omega
  have row (i : Fin 18) : (P.biUnion (F i)).card ≤ P.card*M := calc
    _ ≤ ∑p∈P,(F i p).card := card_biUnion_le
    _ ≤ ∑_p∈P,M := sum_le_sum (each i)
    _ = _ := by simp
  have cover : Z⊆(univ : Finset (Fin 18)).biUnion (fun i => P.biUnion (F i)) := by
    intro z hz
    obtain ⟨win,i,p,hp,d⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨win,d⟩⟩⟩
  have total : Z.card ≤ 18*(P.card*M) := calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑i : Fin 18,(P.biUnion (F i)).card := card_biUnion_le
    _ ≤ ∑_i : Fin 18,P.card*M := sum_le_sum (fun i _ => row i)
    _ = _ := by simp
  have size : h*P.card ≤ 4*Y := prime_band hy
  calc
    h*Z.card ≤ h*(18*(P.card*M)) := Nat.mul_le_mul_left _ total
    _ = 18*((h*P.card)*M) := by ring
    _ ≤ 18*((4*Y)*M) := by gcongr
    _ ≤ 288*X := by
      dsimp [M]
      have q := Nat.div_mul_le_self (3*X) Y
      nlinarith only [q,ymax]

theorem wide_multiples {X Y h : ℕ} (c : ℕ) (ypos : 0 < Y) (ymax : Y ≤ X) (hy : 2^h ≤ Y) :
    let P := (Ioc Y (c*Y)).filter Nat.Prime
    let Z := (Ico X (2*X)).filter fun n => ∃p∈P,p∣n
    h*Z.card ≤ 6*c*X := by
  classical
  intro P Z
  let F (p : ℕ) := (Ico X (2*X)).filter fun n => p∣n
  let M := 2*X/Y+1
  have each (p : ℕ) (hp : p∈P) : (F p).card ≤ M := by
    have py := (mem_Ioc.mp (mem_filter.mp hp).1).1
    rw [←card_range M]
    apply card_le_card_of_injOn (fun n : ℕ => n/p)
    · intro n hn
      have hi := (mem_Ico.mp (mem_filter.mp hn).1).2
      apply mem_range.mpr
      exact Nat.lt_succ_of_le ((Nat.div_le_div_right hi.le).trans (Nat.div_le_div_left py.le ypos))
    · intro a ha b hb eq
      have a0 := Nat.div_mul_cancel (mem_filter.mp ha).2
      have b0 := Nat.div_mul_cancel (mem_filter.mp hb).2
      change a/p=b/p at eq
      rw [eq] at a0
      omega
  have cover : Z⊆P.biUnion F := by
    intro n hn
    obtain ⟨win,p,hp,d⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨win,d⟩⟩
  have count : Z.card ≤ P.card*M := calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑p∈P,(F p).card := card_biUnion_le
    _ ≤ ∑_p∈P,M := sum_le_sum each
    _ = _ := by simp
  have cap : h*P.card ≤ (2*c)*Y := wide_prime_band c hy
  have cut : Y*M ≤ 3*X := by
    have q := Nat.div_mul_le_self (2*X) Y
    dsimp [M]
    nlinarith only [q,ymax]
  calc
    _ ≤ h*(P.card*M) := Nat.mul_le_mul_left _ count
    _ = (h*P.card)*M := by ring
    _ ≤ ((2*c)*Y)*M := Nat.mul_le_mul_right _ cap
    _ = (2*c)*(Y*M) := by ring
    _ ≤ (2*c)*(3*X) := Nat.mul_le_mul_left _ cut
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem dilation_window (R : ℕ→Prop) {d t h : ℕ} (hpD : 0 < d) (ht : 2 ≤ t)
    (td : d ≤ t) (cut : 2^h ≤ t) :
    let hit (x : ℕ) := ∃p : ℕ,p.Prime ∧ R p ∧ p∣x ∧ 8*x<p^3 ∧ p^2 ≤ x
    let Z := (Ico (t^6) (2*t^6)).filter fun n => ¬(hit n ↔ hit (d*n))
    h*Z.card ≤ 24*d*t^6 := by
  intro hit Z
  let X := t^6
  let band (Y : ℕ) := (Ico X (2*X)).filter fun n => ∃p∈(Ioc Y ((2*d)*Y)).filter Nat.Prime,p∣n
  have t2 : t ≤ t^2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 1 ≤ 2)
  have t3 : t ≤ t^3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 1 ≤ 3)
  have loX : 2*t^2 ≤ X := by
    have mul := Nat.mul_le_mul_right (t^2) ht
    have hi := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 3 ≤ 6)
    change 2*t^2 ≤ t^6
    nlinarith
  have hiX : t^3 ≤ X := Nat.pow_le_pow_right (by omega) (by decide)
  have cover : Z⊆band (2*t^2) ∪ band (t^3) := by
    intro n hz
    obtain ⟨win,changeHit⟩ := mem_filter.mp hz
    obtain ⟨lo,hi⟩ := mem_Ico.mp win
    have dn : n ≤ d*n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ d by omega)
    have below {p : ℕ} (pc : 8*n<p^3) : 2*t^2<p := by
      by_contra! small
      have cube := Nat.pow_le_pow_left small 3
      nlinarith only [cube,pc,lo]
    by_cases hx : hit n
    · have fail : ¬ hit (d*n) := fun hd => changeHit ⟨fun _ => hd,fun _ => hx⟩
      obtain ⟨p,prime,rp,pd,pc,ps⟩ := hx
      have upper : p^3 ≤ 8*(d*n) := le_of_not_gt (fun overCube => fail
        ⟨p,prime,rp,pd.mul_left d,overCube,ps.trans dn⟩)
      have top : p ≤ (2*d)*(2*t^2) := by
        by_contra! overSize
        have cube := Nat.pow_le_pow_left overSize.le 3
        have d3 : d ≤ d^3 := by simpa using Nat.pow_le_pow_right hpD (show 1 ≤ 3 by decide)
        have scale := Nat.mul_le_mul_right (t^6) d3
        have nscale := Nat.mul_lt_mul_of_pos_left hi hpD
        nlinarith only [cube,upper,nscale,scale,Nat.zero_le (d^3*t^6)]
      apply mem_union_left
      simp only [band, mem_filter, mem_Ioc]
      exact ⟨win,p,⟨⟨below pc,top⟩,prime⟩,pd⟩
    · have yes : hit (d*n) := by tauto
      obtain ⟨p,prime,rp,pdn,pc,ps⟩ := yes
      have low : 8*n<p^3 := by omega
      have big := below low
      have pd : p∣n := (prime.dvd_mul.mp pdn).resolve_left (fun odd => by
        have := Nat.le_of_dvd hpD odd
        omega)
      have overSq : n<p^2 := lt_of_not_ge (fun small => hx ⟨p,prime,rp,pd,low,small⟩)
      have bot : t^3<p := by
        by_contra! small
        have sq := Nat.pow_le_pow_left small 2
        nlinarith only [lo,sq,overSq]
      have top : p ≤ (2*d)*t^3 := by
        by_contra! overSize
        have sq := Nat.pow_le_pow_left overSize.le 2
        have d2 : d ≤ d^2 := by simpa using Nat.pow_le_pow_right hpD (show 1 ≤ 2 by decide)
        have scale := Nat.mul_le_mul_right (t^6) d2
        have nscale := Nat.mul_lt_mul_of_pos_left hi hpD
        nlinarith only [sq,ps,scale,nscale,Nat.zero_le (d^2*t^6)]
      apply mem_union_right
      simp only [band, mem_filter, mem_Ioc]
      exact ⟨win,p,⟨⟨bot,top⟩,prime⟩,pd⟩
  have a := wide_multiples (2*d) (show 0 < 2*t^2 by positivity) loX (show 2^h ≤ 2*t^2 by omega)
  have b := wide_multiples (2*d) (show 0 < t^3 by positivity) hiX (cut.trans t3)
  have aa : h*(band (2*t^2)).card ≤ 6*(2*d)*X := by
    convert a using 3
    ext n
    simp [band]
  have bb : h*(band (t^3)).card ≤ 6*(2*d)*X := by
    convert b using 3
    ext n
    simp [band]
  have sub := (card_le_card cover).trans (card_union_le ..)
  change h*Z.card ≤ 24*d*X
  nlinarith only [Nat.mul_le_mul_left h sub,aa,bb]

/-- Multiplying the argument by a fixed positive integer changes each individual prime test
on a set of natural density zero. -/
theorem dilation_stable (R : ℕ→Prop) {d : ℕ} (hp : 0 < d) :
    let hit (x : ℕ) := ∃p : ℕ,p.Prime ∧ R p ∧ p∣x ∧ 8*x<p^3 ∧ p^2 ≤ x
    ¬∃D : ℕ,∀L : ℕ,∃N ≥ L,N ≤ D*((range N).filter fun n => ¬(hit n ↔ hit (d*n))).card := by
  classical
  intro hit positive
  obtain ⟨C,cw⟩ := window_density (fun n => ¬(hit n ↔ hit (d*n))) positive
  let h := 24*d*C+1
  obtain ⟨t,large,dense⟩ := cw (max (max 2 d) (2^h))
  let Z := (Ico (t^6) (2*t^6)).filter fun n => ¬(hit n ↔ hit (d*n))
  have bound : h*Z.card ≤ 24*d*t^6 := dilation_window R hp (by omega) (by omega) (by omega)
  change t^6 ≤ C*Z.card at dense
  have x : 0<t^6 := pow_pos (by omega) _
  have contra := Nat.mul_le_mul_left h dense
  have other := Nat.mul_le_mul_left C bound
  dsimp [h] at contra other
  nlinarith only [contra,other,x]

theorem moving_boundaries {t h : ℕ} (ht : 2 ≤ t) (cut : 2^h ≤ t) :
    let X := t^6
    let P (j : Fin 18 × Fin 2) := (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
    let S := (Ico X (2*X)).filter fun m => ∀j : Fin 18 × Fin 2,∃p : ℕ,p.Prime ∧ p%37=2*j.1.val+j.2.val+1 ∧
      p∣m-8+j.1.val ∧ 8*m<p^3 ∧ p^2 ≤ m
    let B := (Ico X (2*X)).filter fun m => ∀j,∃p∈P j,p∣m-8+j.1.val
    h*(S\B).card ≤ 288*X ∧ h*(B\S).card ≤ 288*X := by
  classical
  intro X P S B
  have xbig : 18 ≤ X := by
    have := Nat.pow_le_pow_left ht 6
    change 18 ≤ t^6
    norm_num at this
    omega
  have t2 : t ≤ t^2 := by simpa using Nat.pow_le_pow_right (by omega : 0<t) (by decide : 1 ≤ 2)
  have t3 : t ≤ t^3 := by simpa using Nat.pow_le_pow_right (by omega : 0<t) (by decide : 1 ≤ 3)
  have t23 : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have lowX : 2*t^2 ≤ X := by
    have step := Nat.mul_le_mul_right (t^2) ht
    have := Nat.pow_le_pow_right (by omega : 0<t) (by decide : 3 ≤ 6)
    change 2*t^2 ≤ t^6
    nlinarith
  have hiX : t^3 ≤ X := Nat.pow_le_pow_right (by omega) (by decide)
  let Z (Y : ℕ) := (Ico X (2*X)).filter fun m => ∃i : Fin 18,
    ∃p∈(Ioc Y (2*Y)).filter Nat.Prime,p∣m-8+i.val
  have forward : S\B⊆Z (t^3) := by
    intro m hm
    obtain ⟨ms,nb⟩ := mem_sdiff.mp hm
    obtain ⟨win,ok⟩ := mem_filter.mp ms
    obtain ⟨lo,hi⟩ := mem_Ico.mp win
    apply mem_filter.mpr
    refine ⟨win,?_⟩
    by_contra none
    apply nb
    refine mem_filter.mpr ⟨win,?_⟩
    intro j
    obtain ⟨p,prime,res,d,bot,top⟩ := ok j
    have lower : 2*t^2<p := by
      by_contra! bad
      have cube := Nat.pow_le_pow_left bad 3
      change t^6 ≤ m at lo
      nlinarith only [cube,bot,lo]
    have upper : p ≤ t^3 := by
      by_contra! bad
      have too : p ≤ 2*t^3 := by
        by_contra! oversized
        have sq := Nat.pow_le_pow_left oversized.le 2
        change m < 2*t^6 at hi
        nlinarith only [sq,top,hi,Nat.zero_le (t^6)]
      exact none ⟨j.1,p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨bad,too⟩,prime⟩,d⟩
    exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lower,upper⟩,prime,res⟩,d⟩
  have reverse : B\S⊆Z (2*t^2) := by
    intro m hm
    obtain ⟨mb,ns⟩ := mem_sdiff.mp hm
    obtain ⟨win,ok⟩ := mem_filter.mp mb
    obtain ⟨lo,hi⟩ := mem_Ico.mp win
    apply mem_filter.mpr
    refine ⟨win,?_⟩
    by_contra none
    apply ns
    refine mem_filter.mpr ⟨win,?_⟩
    intro j
    obtain ⟨p,hp,d⟩ := ok j
    obtain ⟨pw,prime,res⟩ := mem_filter.mp hp
    obtain ⟨bot,top⟩ := mem_Ioc.mp pw
    have small : p^2 ≤ m := by
      have sq := Nat.pow_le_pow_left top 2
      change t^6 ≤ m at lo
      nlinarith only [sq,lo]
    have large : 8*m<p^3 := by
      by_contra! bad
      have too : p ≤ 2*(2*t^2) := by
        by_contra! oversized
        have cube := Nat.pow_le_pow_left oversized.le 3
        change m < 2*t^6 at hi
        nlinarith only [cube,bad,hi,Nat.zero_le (t^6)]
      exact none ⟨j.1,p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨bot,too⟩,prime⟩,d⟩
    exact ⟨p,prime,res,d,large,small⟩
  have high := band_centers xbig (show 0<t^3 by positivity) hiX (cut.trans t3)
  have low := band_centers xbig (show 0<2*t^2 by positivity) lowX (show 2^h ≤ 2*t^2 by omega)
  exact ⟨(Nat.mul_le_mul_left h (card_le_card forward)).trans high,
    (Nat.mul_le_mul_left h (card_le_card reverse)).trans low⟩

theorem box_weight {t : ℕ} (ht : 2 ≤ t) :
    let P := (Ioc (2*t^2) (t^3)).filter Nat.Prime
    (∑p∈P,(p:ℚ)⁻¹) ≤ 2 := by
  classical
  intro P
  let Y := t^3
  let C (p : ℕ) := (range (Y/p)).image (fun j => (j+1)*p)
  have yp : 0<Y := pow_pos (by omega) _
  have pp {p : ℕ} (hp : p∈P) : p.Prime := (mem_filter.mp hp).2
  have rangeC {p m : ℕ} (hm : m∈C p) (hp : p∈P) : m∈Icc 1 Y ∧ p∣m := by
    obtain ⟨j,jh,rfl⟩ := mem_image.mp hm
    have cap := Nat.mul_le_mul_right p (Nat.succ_le_of_lt (mem_range.mp jh))
    have bound := cap.trans (Nat.div_mul_le_self Y p)
    exact ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.succ_pos _) (pp hp).pos,bound⟩,dvd_mul_left ..⟩
  have disj : (P:Set ℕ).PairwiseDisjoint C := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro m mp mq
    obtain ⟨win,pd⟩ := rangeC mp hp
    have qd := (rangeC mq hq).2
    have div := ((Nat.coprime_primes (pp hp) (pp hq)).2 ne).mul_dvd_of_dvd_of_dvd pd qd
    have bound := (Nat.le_of_dvd (mem_Icc.mp win).1 div).trans (mem_Icc.mp win).2
    have pmin := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have qmin := (mem_Ioc.mp (mem_filter.mp hq).1).1
    have sq : 2*t^2 ≤ p := pmin.le
    have tq : t ≤ q := by
      have ts := Nat.pow_le_pow_right (show 0<t by omega) (by decide : 1 ≤ 2)
      simp only [pow_one] at ts
      omega
    have prod := Nat.mul_le_mul sq tq
    change p*q ≤ t^3 at bound
    have tpos : 0<t^3 := by positivity
    nlinarith only [prod,bound,tpos]
  have cover : P.biUnion C⊆Icc 1 Y := by
    intro m hm
    obtain ⟨p,hp,mm⟩ := mem_biUnion.mp hm
    exact (rangeC mm hp).1
  have cardC (p : ℕ) (hp : p∈P) : (C p).card=Y/p := by
    change ((range (Y/p)).image _).card=Y/p
    rw [card_image_of_injective _ (fun a b eq => by
      have := Nat.eq_of_mul_eq_mul_right (pp hp).pos eq
      omega),card_range]
  have count : ∑p∈P,Y/p ≤ Y := calc
    _ = ∑p∈P,(C p).card := sum_congr rfl (fun p hp => (cardC p hp).symm)
    _ = (P.biUnion C).card := (card_biUnion disj).symm
    _ ≤ (Icc 1 Y).card := card_le_card cover
    _ = Y := by simp
  have pt (p : ℕ) (hp : p∈P) : (Y:ℚ)*(p:ℚ)⁻¹ ≤ 2*(Y/p:ℕ) := by
    have py := (mem_Ioc.mp (mem_filter.mp hp).1).2
    change p ≤ Y at py
    have dp : 0<Y/p := Nat.div_pos py (pp hp).pos
    have r := Nat.mod_lt Y (pp hp).pos
    have eq := Nat.mod_add_div Y p
    have nat : Y ≤ 2*(Y/p)*p := by
      have add := Nat.mul_le_mul_right p (show Y/p+1 ≤ 2*(Y/p) by omega)
      nlinarith
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ (by exact_mod_cast (pp hp).pos)).2
    exact_mod_cast nat
  have sm := sum_le_sum pt
  simp only [←mul_sum,←Nat.cast_sum] at sm
  have bound : ((∑p∈P,Y/p:ℕ):ℚ) ≤ Y := by exact_mod_cast count
  have pos : (0:ℚ)<Y := by exact_mod_cast yp
  nlinarith only [sm,bound,pos,mul_pos pos (show (0:ℚ)<1 by decide)]

theorem hits_cover (t : ℕ) :
    let P (j : Fin 18 × Fin 2) := (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
    let W := Ico (t^6) (2*t^6)
    let B := W.filter fun m => ∀j,∃p∈P j,p∣m-8+j.1.val
    let C (f : Fin 18 × Fin 2→ℕ) := W.filter fun m => ∀j,f j∣m-8+j.1.val
    B.card ≤ ∑f∈Fintype.piFinset P,(C f).card := by
  classical
  intro P W B C
  have sub : B⊆(Fintype.piFinset P).biUnion C := by
    intro m hm
    obtain ⟨win,ok⟩ := mem_filter.mp hm
    choose f hf hd using ok
    exact mem_biUnion.mpr ⟨f,Fintype.mem_piFinset.mpr hf,mem_filter.mpr ⟨win,hd⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

theorem exact_hits {t : ℕ} (ht : 2 ≤ t) :
    let P (j : Fin 18 × Fin 2) := (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
    let W := Ico (t^6) (2*t^6)
    let B := W.filter fun m => ∀j,∃p∈P j,p∣m-8+j.1.val
    let C (f : Fin 18 × Fin 2→ℕ) := W.filter fun m => ∀j,f j∣m-8+j.1.val
    (∑f∈Fintype.piFinset P,(C f).card)=B.card := by
  classical
  intro P W B C
  let choices := Fintype.piFinset P
  have tlarge : 64 ≤ t^6 := by simpa using Nat.pow_le_pow_left ht 6
  have disj : (choices:Set (Fin 18 × Fin 2→ℕ)).PairwiseDisjoint C := by
    intro f hf g hg ne
    apply disjoint_left.mpr
    intro m fm gm
    obtain ⟨win,fd⟩ := mem_filter.mp fm
    obtain ⟨_,gd⟩ := mem_filter.mp gm
    obtain ⟨ml,mh⟩ := mem_Ico.mp win
    have fP := Fintype.mem_piFinset.mp hf
    have gP := Fintype.mem_piFinset.mp hg
    apply ne
    funext j
    by_contra neq
    let k : Fin 18 × Fin 2 := (j.1,⟨1-j.2.val,by omega⟩)
    let p := f j
    let q := g j
    let r := f k
    obtain ⟨pw,pp,pr⟩ := mem_filter.mp (fP j)
    obtain ⟨qw,qp,qr⟩ := mem_filter.mp (gP j)
    obtain ⟨rw',rp,rr⟩ := mem_filter.mp (fP k)
    have different : 2*j.1.val+j.2.val+1 ≠ 2*k.1.val+k.2.val+1 := by
      have j2 := j.2.isLt
      dsimp [k]
      omega
    have pr_ne : p≠r := fun eq => different (pr.symm.trans ((congrArg (·%37) eq).trans rr))
    have qr_ne : q≠r := fun eq => different (qr.symm.trans ((congrArg (·%37) eq).trans rr))
    have pqcop := (Nat.coprime_primes pp qp).2 neq
    have rest : (p*q).Coprime r := Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_primes pp rp).2 pr_ne,(Nat.coprime_primes qp rp).2 qr_ne⟩
    have all : p*q*r∣m-8+j.1.val := rest.mul_dvd_of_dvd_of_dvd (pqcop.mul_dvd_of_dvd_of_dvd (fd j) (gd j)) (fd k)
    have jlo := j.1.isLt
    have upper := Nat.le_of_dvd (show 0 < m-8+j.1.val by omega) all
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (mem_Ioc.mp pw).1.le (mem_Ioc.mp qw).1.le) (mem_Ioc.mp rw').1.le
    change (2*t^2)*(2*t^2)*(2*t^2) ≤ p*q*r at lower
    have top : m-8+j.1.val < 3*t^6 := by omega
    nlinarith only [lower,upper,top,Nat.zero_le (t^6)]
  have sub : choices.biUnion C ⊆ B := by
    intro m hm
    obtain ⟨f,hf,hit⟩ := mem_biUnion.mp hm
    obtain ⟨w,ds⟩ := mem_filter.mp hit
    exact mem_filter.mpr ⟨w,fun j => ⟨f j,Fintype.mem_piFinset.mp hf j,ds j⟩⟩
  exact le_antisymm ((card_biUnion disj).symm ▸ card_le_card sub) (hits_cover t)

theorem normalized_weight {t : ℕ} (ht : 2 ≤ t) :
    let P (j : Fin 18 × Fin 2) := (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
    (∑f∈Fintype.piFinset P,∏j,(f j:ℚ)⁻¹) ≤ (1/18:ℚ)^36 := by
  classical
  intro P
  let Q := (Ioc (2*t^2) (t^3)).filter Nat.Prime
  let F (j : Fin 18 × Fin 2) := ∑p∈P j,(p:ℚ)⁻¹
  have pair : (↑(univ : Finset (Fin 18 × Fin 2)) : Set (Fin 18 × Fin 2)).PairwiseDisjoint P := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro p pa pb
    have ha := (mem_filter.mp pa).2.2
    have hb := (mem_filter.mp pb).2.2
    have ra := a.2.isLt
    have rb := b.2.isLt
    apply ne
    apply Prod.ext <;> apply Fin.ext <;> omega
  have cover : (univ.biUnion P)⊆Q := by
    intro p hp
    obtain ⟨j,_,pP⟩ := mem_biUnion.mp hp
    obtain ⟨w,pr,_⟩ := mem_filter.mp pP
    exact mem_filter.mpr ⟨w,pr⟩
  have sumF : ∑j,F j ≤ 2 := by
    dsimp only [F]
    rw [←sum_biUnion pair]
    exact (sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => by positivity)).trans (box_weight ht)
  have F0 (j : Fin 18 × Fin 2) : 0 ≤ F j := sum_nonneg (fun _ _ => by positivity)
  let R (j : Fin 18 × Fin 2) := (F j:ℝ)
  have bound : ∑j,R j ≤ 2 := by dsimp only [R]; exact_mod_cast sumF
  have pos (j : Fin 18 × Fin 2) : 0 ≤ R j := by dsimp only [R]; exact_mod_cast F0 j
  have gm := Real.geom_mean_le_arith_mean (univ : Finset (Fin 18 × Fin 2)) (fun _ => 1) R
    (by intros; norm_num) (by norm_num) (fun j _ => pos j)
  have mean : (∏j,R j)^((36:ℝ)⁻¹) ≤ (1/18:ℝ) := by
    norm_num [Fintype.card_prod] at gm
    linarith
  have prodpos : 0 ≤ ∏j,R j := prod_nonneg (fun j _ => pos j)
  have pow := Real.rpow_le_rpow (Real.rpow_nonneg prodpos _) mean (show (0:ℝ) ≤ 36 by norm_num)
  rw [←Real.rpow_mul prodpos] at pow
  norm_num at pow
  rw [←Finset.prod_univ_sum P (fun (_ : Fin 18 × Fin 2) (p : ℕ) => (p:ℚ)⁻¹)]
  change (∏j,F j) ≤ (1/18:ℚ)^36
  have final : (∏j,R j) ≤ (1/18:ℝ)^36 := by norm_num; exact pow
  have casted : ((∏j,F j:ℚ):ℝ) ≤ (((1/18:ℚ)^36:ℚ):ℝ) := by
    push_cast
    exact final
  exact (Rat.cast_le (K:=ℝ)).1 casted

theorem gap_between_multiples {p u v : ℕ} (uv : u<v) (du : p∣u) (dv : p∣v) : u+p ≤ v := by
  have delta := Nat.le_of_dvd (Nat.sub_pos_of_lt uv) (Nat.dvd_sub dv du)
  omega

theorem transport_cutoffs {m x p : ℕ} (prime : p.Prime) (big : 72<p) (div : p∣x)
    (nonsq : x≠p^2) (lo : m ≤ x+9) (hi : x ≤ m+9) :
    (8*m<p^3 ↔ 8*x<p^3) ∧ (p^2 ≤ m ↔ p^2 ≤ x) := by
  have odd : Odd (p^3) := (prime.odd_of_ne_two (by omega)).pow
  have parity := Nat.odd_iff.mp odd
  have notcube : 8*x≠p^3 := by omega
  have d8 : p∣8*x := div.mul_left 8
  have d3 : p∣p^3 := dvd_pow_self _ (by decide)
  have d2 : p∣p^2 := dvd_pow_self _ (by decide)
  have lg : 8*x+p ≤ p^3 ∨ p^3+p ≤ 8*x :=
    (lt_or_gt_of_ne notcube).imp (fun h => gap_between_multiples h d8 d3) (fun h => gap_between_multiples h d3 d8)
  have ug : x+p ≤ p^2 ∨ p^2+p ≤ x :=
    (lt_or_gt_of_ne nonsq).imp (fun h => gap_between_multiples h div d2) (fun h => gap_between_multiples h d2 div)
  omega

theorem intrinsic_shifts {m : ℕ} (large : 50000 ≤ m) :
    (∀j : Fin 18 × Fin 2,∃p : ℕ,p.Prime ∧ p%37=2*j.1.val+j.2.val+1 ∧
      p∣m-8+j.1.val ∧ 8*m<p^3 ∧ p^2 ≤ m) ↔
    (∀j : Fin 18 × Fin 2,∃p : ℕ,p.Prime ∧ p%37=2*j.1.val+j.2.val+1 ∧
      p∣m-8+j.1.val ∧ 8*(m-8+j.1.val)<p^3 ∧ p^2 ≤ m-8+j.1.val) := by
  let x (i : Fin 18) := m-8+i.val
  let ref (b : Bool) (i : Fin 18) := if b then m else x i
  let good (b : Bool) := ∀j : Fin 18 × Fin 2,∃p : ℕ,p.Prime ∧ p%37=2*j.1.val+j.2.val+1 ∧
    p∣x j.1 ∧ 8*ref b j.1<p^3 ∧ p^2 ≤ ref b j.1
  change good true ↔ good false
  have transfer (b c : Bool) (ok : good b) : good c := by
    intro j
    let k : Fin 18 × Fin 2 := (j.1,⟨1-j.2.val,by omega⟩)
    obtain ⟨p,prime,res,div,bot,top⟩ := ok j
    obtain ⟨r,rp,rr,rd,_,_⟩ := ok k
    have diff : p≠r := by
      intro eq
      have same := res.symm.trans ((congrArg (·%37) eq).trans rr)
      have j2 := j.2.isLt
      dsimp [k] at same
      omega
    have nr : x j.1≠p^2 := by
      intro eq
      change r∣x j.1 at rd
      rw [eq] at rd
      exact diff ((Nat.prime_dvd_prime_iff_eq rp prime).1 (rp.dvd_of_dvd_pow rd)).symm
    have ji := j.1.isLt
    have lo : m ≤ x j.1+9 := by dsimp [x]; omega
    have hi : x j.1 ≤ m+9 := by dsimp [x]; omega
    have refbig : 49991 ≤ ref b j.1 := by cases b <;> simp [ref] <;> omega
    have pbig : 72<p := by
      by_contra! small
      have bound := Nat.pow_le_pow_left small 3
      norm_num at bound
      omega
    obtain ⟨dl,du⟩ := transport_cutoffs prime pbig div nr lo hi
    refine ⟨p,prime,res,div,?_⟩
    cases b <;> cases c <;> simp only [ref,Bool.false_eq_true,if_false,if_true] at bot top ⊢ <;> tauto
  exact ⟨transfer true false,transfer false true⟩

/-- Lower reciprocal mass in the 36 individual progressions suffices for the converse. -/
theorem calibration_of_classes {D T : ℕ} (each : ∀t ≥ T,∀j : Fin 18 × Fin 2,
    1 ≤ (D:ℚ)*(∑p∈(Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1),(p:ℚ)⁻¹)) :
    ∀t ≥ T,
      let P (j : Fin 18 × Fin 2) := (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
      1 ≤ ((D^36:ℕ):ℚ)*(∑f∈Fintype.piFinset P,∏j,(f j:ℚ)⁻¹) := by
  intro t ht P
  have product := prod_le_prod (s:=univ) (f:=fun _ : Fin 18 × Fin 2 => (1:ℚ))
    (g:=fun j => (D:ℚ)*(∑p∈P j,(p:ℚ)⁻¹)) (fun _ _ => by decide) (fun j _ => each t ht j)
  rw [←Finset.prod_univ_sum P (fun (_ : Fin 18 × Fin 2) (p : ℕ) => (p:ℚ)⁻¹)]
  simpa only [prod_const_one,prod_mul_distrib,prod_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_pow] using product

theorem keep_density {A B : Finset ℕ} {X K : ℕ} (large : X ≤ K*A.card)
    (error : (576*K)*(A\B).card ≤ 288*X) : X ≤ (2*K)*B.card := by
  classical
  have sub : A⊆B∪(A\B) := by
    intro x hx
    by_cases h : x∈B
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  have bound := (card_le_card sub).trans (card_union_le ..)
  have total := large.trans (Nat.mul_le_mul_left K bound)
  nlinarith only [total,error]

/-- The boundary-prime error in either direction. -/
def H1 : Prop := ∀t h : ℕ, 2 ≤ t → 2^h ≤ t →
    let X := t^6
    let P (j : Fin 18 × Fin 2) := (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
    let S := (Ico X (2*X)).filter fun m => ∀j : Fin 18 × Fin 2,∃p : ℕ,p.Prime ∧ p%37=2*j.1.val+j.2.val+1 ∧
      p∣m-8+j.1.val ∧ 8*m<p^3 ∧ p^2 ≤ m
    let B := (Ico X (2*X)).filter fun m => ∀j,∃p∈P j,p∣m-8+j.1.val
    h*(S\B).card ≤ 288*X ∧ h*(B\S).card ≤ 288*X

/-- Positive upper natural density of a fixed set of centers with the prescribed prime factors. -/
def H2 : Prop := ∃D : ℕ,∀L : ℕ,∃N ≥ L,N ≤ D*((range N).filter fun m =>
    ∀j : Fin 18 × Fin 2,∃p : ℕ,p.Prime ∧ p%37=2*j.1.val+j.2.val+1 ∧
      p∣m-8+j.1.val ∧ 8*(m-8+j.1.val)<p^3 ∧ p^2 ≤ m-8+j.1.val).card

theorem boundary_proved : H1 := fun _ _ ht cut => moving_boundaries ht cut

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂
  let stationary (m : ℕ) := ∀j : Fin 18 × Fin 2,∃p : ℕ,p.Prime ∧ p%37=2*j.1.val+j.2.val+1 ∧
      p∣m-8+j.1.val ∧ 8*m<p^3 ∧ p^2 ≤ m
  let intrinsic (m : ℕ) := ∀j : Fin 18 × Fin 2,∃p : ℕ,p.Prime ∧ p%37=2*j.1.val+j.2.val+1 ∧
      p∣m-8+j.1.val ∧ 8*(m-8+j.1.val)<p^3 ∧ p^2 ≤ m-8+j.1.val
  obtain ⟨A,dense⟩ := window_density intrinsic h₂
  refine ⟨2*A,?_⟩
  intro L
  let h := 576*A
  obtain ⟨t,large,good⟩ := dense (max (max L 10) (2^h))
  let X := t^6
  let P (j : Fin 18 × Fin 2) := (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
  let win := Ico X (2*X)
  let S := win.filter stationary
  let B := win.filter fun m => ∀j,∃p∈P j,p∣m-8+j.1.val
  let C (f : Fin 18 × Fin 2→ℕ) := win.filter fun m => ∀j,f j∣m-8+j.1.val
  let w : ℚ := ∑f∈Fintype.piFinset P,∏j,(f j:ℚ)⁻¹
  have ht : 2 ≤ t := by omega
  have cut : 2^h ≤ t := by omega
  have tests {m : ℕ} (hm : m∈win) : stationary m ↔ intrinsic m := by
    apply intrinsic_shifts
    have := Nat.pow_le_pow_left (show 10 ≤ t by omega) 6
    norm_num at this
    have low := (mem_Ico.mp hm).1
    change t^6 ≤ m at low
    omega
  have bd : h*(S\B).card ≤ 288*X := (h₁ t h ht cut).1
  have same : win.filter intrinsic=S := filter_congr (fun m hm => (tests hm).symm)
  have good' : X ≤ A*S.card := by rw [←same]; exact good
  have count := keep_density good' bd
  have eq : (∑f∈Fintype.piFinset P,(C f).card)=B.card := exact_hits ht
  have weight : w ≤ (1/18:ℚ)^36 := normalized_weight ht
  have one : w ≤ 1 := weight.trans (by norm_num)
  refine ⟨t,by omega,?_⟩
  change (t:ℚ)^6*w ≤ ((2*A:ℕ):ℚ)*((∑f∈Fintype.piFinset P,(C f).card:ℕ):ℚ)
  rw [eq]
  calc
    _ ≤ (t:ℚ)^6 := by simpa using (mul_le_mul_of_nonneg_left one (show (0:ℚ) ≤ (t:ℚ)^6 by positivity))
    _ ≤ _ := by exact_mod_cast count

/-- A uniform lower bound for the reciprocal prime mass supplies the converse. -/
theorem density_of_parent (parent : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2)
    (calibration : ∃D T : ℕ,∀t ≥ T,
      let P (j : Fin 18 × Fin 2) := (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
      1 ≤ (D:ℚ)*(∑f∈Fintype.piFinset P,∏j,(f j:ℚ)⁻¹)) : H2 := by
  obtain ⟨D,T,cal⟩ := calibration
  obtain ⟨K,works⟩ := parent
  let A := D*K
  let h := 576*A
  let stationary (m : ℕ) := ∀j : Fin 18 × Fin 2,∃p : ℕ,p.Prime ∧ p%37=2*j.1.val+j.2.val+1 ∧
      p∣m-8+j.1.val ∧ 8*m<p^3 ∧ p^2 ≤ m
  let intrinsic (m : ℕ) := ∀j : Fin 18 × Fin 2,∃p : ℕ,p.Prime ∧ p%37=2*j.1.val+j.2.val+1 ∧
      p∣m-8+j.1.val ∧ 8*(m-8+j.1.val)<p^3 ∧ p^2 ≤ m-8+j.1.val
  refine ⟨4*A,?_⟩
  intro L
  obtain ⟨t,large,target⟩ := works (max (max (max L T) 10) (2^h))
  let X := t^6
  let P (j : Fin 18 × Fin 2) := (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37=2*j.1.val+j.2.val+1)
  let win := Ico X (2*X)
  let S := win.filter stationary
  let B := win.filter fun m => ∀j,∃p∈P j,p∣m-8+j.1.val
  let C (f : Fin 18 × Fin 2→ℕ) := win.filter fun m => ∀j,f j∣m-8+j.1.val
  let w : ℚ := ∑f∈Fintype.piFinset P,∏j,(f j:ℚ)⁻¹
  have ht : 2 ≤ t := by omega
  have cut : 2^h ≤ t := by omega
  have tests {m : ℕ} (hm : m∈win) : stationary m ↔ intrinsic m := by
    apply intrinsic_shifts
    have := Nat.pow_le_pow_left (show 10 ≤ t by omega) 6
    norm_num at this
    have low := (mem_Ico.mp hm).1
    change t^6 ≤ m at low
    omega
  have low : 1 ≤ (D:ℚ)*w := cal t (by omega)
  have eq : (∑f∈Fintype.piFinset P,(C f).card)=B.card := exact_hits ht
  change (t:ℚ)^6*w ≤ (K:ℚ)*((∑f∈Fintype.piFinset P,(C f).card:ℕ):ℚ) at target
  rw [eq] at target
  have left := mul_le_mul_of_nonneg_left low (show (0:ℚ) ≤ (t:ℚ)^6 by positivity)
  have right := mul_le_mul_of_nonneg_left target (show (0:ℚ) ≤ D by positivity)
  have qr : (t:ℚ)^6 ≤ ((D:ℚ)*K)*(B.card:ℚ) := by nlinarith only [left,right]
  have cap : X ≤ A*B.card := by exact_mod_cast qr
  have bd : h*(B\S).card ≤ 288*X := (moving_boundaries ht cut).2
  have free := keep_density cap bd
  have sub : S⊆(range (2*X)).filter intrinsic := by
    intro m hm
    obtain ⟨win,sm⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp win).2,(tests win).1 sm⟩
  have tg : t ≤ X := by simpa using Nat.pow_le_pow_right (by omega : 0<t) (show 1 ≤ 6 by decide)
  refine ⟨2*X,by omega,?_⟩
  change 2*X ≤ 4*A*((range (2*X)).filter intrinsic).card
  have count := free.trans (Nat.mul_le_mul_left (2*A) (card_le_card sub))
  nlinarith only [count]

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2
