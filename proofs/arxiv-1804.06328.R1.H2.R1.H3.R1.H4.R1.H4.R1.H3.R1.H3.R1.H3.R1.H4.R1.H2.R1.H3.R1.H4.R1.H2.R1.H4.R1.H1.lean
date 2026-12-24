import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/-!
# A denominator restriction for a uniform arm

If the prime projection of S has population A outside a single central
class, its order-p Fourier coefficient has magnitude |s-pA|. Write the
size of the other set as a squarefree integer times D squared. Formal
duality forces s to divide DpA. Joint work by Codex d6d80914 and 4e1cd5b1.
-/

namespace UniformAxis
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset
variable {N q : ℕ} [NeZero N] [Fact q.Prime]

private lemma divide {s y t : ℕ} (pos : 0 < s) (sf : Squarefree t)
    (d : s^2 ∣ t*y^2) : s ∣ y := by
  let g := s.gcd y
  have gp : 0 < g := Nat.gcd_pos_of_pos_left y pos
  have co : (s/g).Coprime (y/g) := Nat.coprime_div_gcd_div_gcd gp
  have sm : g*(s/g)=s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s y)
  have ym : g*(y/g)=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right s y)
  have di : (s/g)^2 ∣ t*(y/g)^2 := by
    apply Nat.dvd_of_mul_dvd_mul_left (pow_pos gp 2)
    rwa [mul_left_comm _ t,← mul_pow,← mul_pow,sm,ym]
  have z : (s/g)^2 ∣ t := (co.pow 2 2).dvd_of_dvd_mul_right di
  have one : s/g=1 := Nat.isUnit_iff.mp (sf _ (by rwa [← pow_two]))
  rw [one,mul_one] at sm
  exact sm ▸ (show g ∣ y from Nat.gcd_dvd_right _ _)

private lemma denom {s t x n D t₀ : ℕ} (pos : 0 < s) (eq : t=t₀*D^2) (sf : Squarefree t₀)
    (identity : t*(s^2+x^2)=s^2*n+2*t*s*x) : s ∣ D*x := by
  let z : ℤ := (D:ℤ)*((s:ℤ)-x)
  have iz : (t₀:ℤ)*z^2=(s:ℤ)^2*n := by
    rw [eq] at identity
    have e : (t₀:ℤ)*D^2*(s^2+(x:ℤ)^2)=(s:ℤ)^2*n+2*(t₀*D^2)*s*x := by
      exact_mod_cast identity
    unfold z
    linear_combination e
  have div : s^2 ∣ t₀*z.natAbs^2 := by
    refine ⟨n,?_⟩
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs iz
  have h := divide pos sf div
  have hi : (s:ℤ) ∣ z := by
    exact Int.natCast_dvd.mpr h
  have target : (s:ℤ) ∣ (D:ℤ)*x := by
    unfold z at hi
    rw [mul_sub] at hi
    exact (dvd_sub_right (dvd_mul_left (s:ℤ) (D:ℤ))).mp hi
  exact_mod_cast target

private lemma vanish (g : ZMod N →+* ZMod q) (x : ZMod N) :
    g x = 0 ↔ q ∣ x.val := by
  rw [← ZMod.natCast_eq_zero_iff x.val q, ← map_natCast g, ZMod.natCast_zmod_val]

private lemma h_ann (g : ZMod N →+* ZMod q) (d : ℕ) (e : N=d*q)
    (x : ZMod N) : x * (d:ZMod N) = 0 ↔ g x = 0 := by
  rw [vanish]
  conv => lhs; lhs; lhs; rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  conv => lhs; lhs; rw [e,Nat.mul_comm d q]
  have pos : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at e; exact NeZero.ne N e)
  exact ⟨Nat.dvd_of_mul_dvd_mul_right pos,fun h => Nat.mul_dvd_mul_right h _⟩


theorem solve : ∀ (N p : ℕ) [NeZero N], p.Prime → p ∣ N →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T →
    ∀ i : ZMod p,
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    (∀ u u', u≠0 → u'≠0 → A u=A u') →
    S.card = A 0 + (p-1)*A 1 ∧
    T.card*(S.card^2+(p*A 1)^2) = S.card^2*nu T ((N/p:ℕ):ZMod N)+2*T.card*S.card*(p*A 1) ∧
    (∀ D t₀ : ℕ, T.card=t₀*D^2 → Squarefree t₀ → S.card ∣ D*(p*A 1)) := by
  intro N q _ hq dq S T hd i A uni
  have : Fact q.Prime := ⟨hq⟩
  let g := ZMod.castHom dq (ZMod q)
  let d := N/q
  have e : N=d*q := (Nat.div_mul_cancel dq).symm
  let h := (d:ZMod N)
  let c (i : ZMod q) := chi N h (i.val:ZMod N)
  have reduce (y : ZMod N) (i : ZMod q) (a : g y = i) : chi N h y = c i := by
    have z : ((i.val:ZMod N)-y)*h = 0 := (h_ann g d e _).mpr (by simp [a])
    have u : chi N h ((i.val:ZMod N)-y) = 1 := by
      rw [chi_eq_exp_of_intCast h _ 0 (by rw [Int.cast_zero,z])]
      simp
    unfold c
    conv => rhs; arg 3; rw [← sub_add_cancel (i.val:ZMod N) y]
    rw [chi_add_right,u,one_mul]
  have nc : chi N h 1 ≠ 1 := by
    rw [chi_symm]
    apply chi_one_ne_one
    intro hz
    exact one_ne_zero (show (1:ZMod q) = 0 by
      simpa only [map_one] using (h_ann g d e 1).mp (by rw [one_mul]; exact hz))
  have ortho : ∑ i, c i = 0 := by
    have eq : chi N h 1 * ∑ i, c i = ∑ i, c i := by
      rw [mul_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft (1:ZMod q)) c)
      refine sum_congr rfl fun i _ => ?_
      unfold c
      rw [← chi_add_right]
      exact reduce _ _ (by simp)
    exact (mul_eq_zero.mp (show (chi N h 1 - 1) * (∑ i, c i) = 0 by
      rw [sub_mul,one_mul,eq,sub_self])).resolve_left (sub_ne_zero.mpr nc)
  let f (x : ZMod N) := (x.val:ZMod q)-i
  have all : (∑ u, A u)=S.card := (card_eq_sum_card_fiberwise
    (s:=S) (t:=univ) (f:=f) (fun _ _ => mem_univ _)).symm
  have size : S.card = A 0+(q-1)*A 1 := by
    rw [← all,← add_sum_erase _ _ (mem_univ 0)]
    congr 1
    calc
      _ = ∑ _u ∈ (univ : Finset (ZMod q)).erase 0, A 1 :=
        sum_congr rfl fun u hu => uni u 1 (mem_erase.mp hu).1 one_ne_zero
      _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul]
  have fc (x : ZMod N) : chi N h x=c (f x+i) := by
    apply reduce
    unfold f
    rw [sub_add_cancel,← map_natCast g,ZMod.natCast_zmod_val]
  have total : (∑ x ∈ S, chi N h x) = ∑ u, (A u:ℂ)*c (u+i) := by
    rw [← sum_fiberwise S f]
    refine sum_congr rfl fun u _ => ?_
    have m : ∑ x ∈ S with f x=u, chi N h x = ∑ _x ∈ S with f _x=u, c (u+i) := by
      exact sum_congr rfl fun x hx => by rw [fc,(mem_filter.mp hx).2]
    rw [m,sum_const,nsmul_eq_mul]
  have cancel : (∑ u, (A u:ℂ)*c (u+i)) - ∑ u : ZMod q, (A 1:ℂ)*c (u+i) =
      ((A 0:ℂ)-A 1)*c i := by
    rw [← sum_sub_distrib,sum_eq_single_of_mem 0 (mem_univ _) ?_,zero_add,sub_mul]
    intro u _ hu
    rw [uni u 1 hu one_ne_zero,sub_self]
  have vanishSum : (∑ u : ZMod q, (A 1:ℂ)*c (u+i))=0 := by
    rw [← mul_sum,show (∑ u, c (u+i))=∑ u, c u from Equiv.sum_comp (Equiv.addRight i) c,ortho,mul_zero]
  rw [vanishSum,sub_zero] at cancel
  have value : ((A 0:ℂ)-A 1) = (S.card:ℂ) - ↑(q*A 1) := by
    have sz : S.card+A 1 = A 0+q*A 1 := by
      rw [size,Nat.sub_mul,one_mul]
      have := Nat.mul_le_mul_right (A 1) hq.one_lt.le
      omega
    have eq : (S.card:ℂ)+A 1=A 0+↑(q*A 1) := by exact_mod_cast sz
    linear_combination -eq
  have en := hd.2.2 h
  have nn : ‖c i‖=1 := norm_chi _ _
  rw [total,cancel,value,norm_mul,nn,mul_one,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] at en
  have eq : (T.card:ℝ)*(S.card^2+((q*A 1:ℕ):ℝ)^2) =
      (S.card:ℝ)^2*nu T h+2*T.card*S.card*↑(q*A 1) := by linear_combination en
  have eqn : T.card*(S.card^2+(q*A 1)^2) = S.card^2*nu T h+2*T.card*S.card*(q*A 1) := by
    exact_mod_cast eq
  exact ⟨size,eqn,fun _ _ he hs => denom hd.1.card_pos he hs eqn⟩

end UniformAxis

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := UniformAxis.solve
