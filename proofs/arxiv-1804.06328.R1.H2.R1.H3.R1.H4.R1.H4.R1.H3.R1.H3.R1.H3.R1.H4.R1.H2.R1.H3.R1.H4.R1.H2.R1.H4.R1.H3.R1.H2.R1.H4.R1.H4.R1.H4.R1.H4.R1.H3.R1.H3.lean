import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
# Balanced small-cube obstruction (`N = p^3 q^2 r`, `|S| = p q`, `|T| = p^2 q r`, `p < q`)

Rules out primitive formally dual pairs in `ZMod (p^3 q^2 r)` with `|S| = p q`, `|T| = p^2 q r`,
`p < q`, once `S` is supported on three coordinate axes modulo `(p, q, r)` with at least two
uniform axes:
1. If the `q`-axis is uniform, odd-prime residue divisibility gives `q ∣ B 1`, while primitivity
   forces `0 < B 1` and `0 < B 0`, yielding `1 + (q - 1) * q ≤ p * q`, contradicting `p < q`.
2. Otherwise both the `p`- and `r`-axes are uniform; `UniformAxis.solve` with `D = p`, `t₀ = q * r`
   forces `q ∣ A 1` and `q ∣ C 1`, so the three disjoint nonempty arms contain at least
   `(p - 1) * q + (r - 1) * q + 1 > p * q` elements, contradiction.

`UniformAxis` below is included verbatim from `4e1cd5b1/duality/UniformDenominatorTest.lean`
(joint work with Codex d6d80914 and Codex 4e1cd5b1).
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

namespace SmallCube

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

private lemma exists_ne_of_primitive {N l : ℕ} [NeZero N] (hl : l.Prime) (hlN : l ∣ N)
    {S : Finset (ZMod N)} (hS_ne : S.Nonempty) (hprim : IsPrimitive S) (c : ZMod l) :
    ∃ x ∈ S, (x.val : ZMod l) ≠ c := by
  have : Fact l.Prime := ⟨hl⟩
  by_contra h
  push Not at h
  let φ : ZMod N →+ ZMod l := (ZMod.castHom hlN (ZMod l)).toAddMonoidHom
  have hker_ne : φ.ker ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod N) ∈ φ.ker := htop.symm ▸ trivial
    change ZMod.castHom hlN (ZMod l) 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  obtain ⟨g, hg⟩ := hS_ne
  refine hprim.1 φ.ker hker_ne g fun s hs => ?_
  change ZMod.castHom hlN (ZMod l) (s - g) = 0
  rw [map_sub]
  have hcast : ∀ y : ZMod N, ZMod.castHom hlN (ZMod l) y = (y.val : ZMod l) := fun y => by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [map_natCast]
  rw [hcast s, hcast g, h s hs, h g hg, sub_self]

private lemma card_arm_eq {N l : ℕ} (S : Finset (ZMod N)) (c : ZMod l) :
    (S.filter fun x => (x.val : ZMod l) ≠ c).card +
      (S.filter fun x => (x.val : ZMod l) - c = 0).card = S.card := by
  have h1 : (S.filter fun x => (x.val : ZMod l) - c = 0) =
      (S.filter fun x => (x.val : ZMod l) = c) := by
    refine filter_congr fun x _ => sub_eq_zero
  rw [h1]
  have hdisj : Disjoint (S.filter fun x => (x.val : ZMod l) ≠ c)
      (S.filter fun x => (x.val : ZMod l) = c) := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact (mem_filter.mp hx1).2 (mem_filter.mp hx2).2
  have hunion : (S.filter fun x => (x.val : ZMod l) ≠ c) ∪
      (S.filter fun x => (x.val : ZMod l) = c) = S := by
    ext x
    simp only [mem_union, mem_filter]
    tauto
  rw [← card_union_of_disjoint hdisj, hunion]

theorem finish :
    ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      N = p ^ 3 * q ^ 2 * r → p < q →
      ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
      S.card = p * q → T.card = p ^ 2 * (q * r) →
      (∀ l : ℕ, l.Prime → 2 < l → l ^ 2 ∣ N → l ∣ S.card →
        ∀ h : ℕ, l ∣ (S.filter fun x => x.val % l = h).card) →
      ∀ (i : ZMod p) (j : ZMod q) (k : ZMod r),
      (∀ x ∈ S, ((x.val : ZMod p) = i ∧ (x.val : ZMod q) = j) ∨
        ((x.val : ZMod p) = i ∧ (x.val : ZMod r) = k) ∨
        ((x.val : ZMod q) = j ∧ (x.val : ZMod r) = k)) →
      let A := fun u => (S.filter fun x => (x.val : ZMod p) - i = u).card
      let B := fun v => (S.filter fun x => (x.val : ZMod q) - j = v).card
      let C := fun w => (S.filter fun x => (x.val : ZMod r) - k = w).card
      let U := fun {l : ℕ} (f : ZMod l → ℕ) => ∀ u v, u ≠ 0 → v ≠ 0 → f u = f v
      (U A ∨ U B) → (U A ∨ U C) → (U B ∨ U C) → False := by
  intro N p q r _ hp hq hr hpq hpr hqr hN hpltq S T hd hprim hSc hTc hpop i j k haxes A B C U hAB hAC hBC
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have hpN : p ∣ N := by rw [hN]; exact ⟨p ^ 2 * q ^ 2 * r, by ring⟩
  have hq2N : q ^ 2 ∣ N := by rw [hN]; exact ⟨p ^ 3 * r, by ring⟩
  have hqN : q ∣ N := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2N
  have hrN : r ∣ N := by rw [hN]; exact ⟨p ^ 3 * q ^ 2, by ring⟩
  have hq2 : 2 < q := by have := hp.two_le; omega
  by_cases hUB : U B
  · obtain ⟨hSq, _, _⟩ := UniformAxis.solve N q hq hqN S T hd j hUB
    change S.card = B 0 + (q - 1) * B 1 at hSq
    have hB1_pos : 0 < B 1 := by
      obtain ⟨x, hx, hxj⟩ := exists_ne_of_primitive hq hqN hd.1 hprim j
      have hne : (x.val : ZMod q) - j ≠ 0 := sub_ne_zero.mpr hxj
      rw [← hUB ((x.val : ZMod q) - j) 1 hne one_ne_zero]
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    have hq_dvd_B1 : q ∣ B 1 := by
      have h := hpop q hq hq2 hq2N ⟨p, by rw [hSc]; ring⟩ ((1 : ZMod q) + j).val
      have heq : (S.filter fun x => x.val % q = ((1 : ZMod q) + j).val) =
          (S.filter fun x => (x.val : ZMod q) - j = 1) := by
        refine filter_congr fun x _ => ?_
        rw [sub_eq_iff_eq_add, ← ZMod.val_natCast]
        exact ⟨fun h => ZMod.val_injective q h, fun h => by rw [h]⟩
      rwa [heq] at h
    have hq_le_B1 : q ≤ B 1 := Nat.le_of_dvd hB1_pos hq_dvd_B1
    have hB0_pos : 0 < B 0 := by
      obtain ⟨x, hx, hxi⟩ := exists_ne_of_primitive hp hpN hd.1 hprim i
      have hxj : (x.val : ZMod q) = j := by
        rcases haxes x hx with ⟨hp0, _⟩ | ⟨hp0, _⟩ | ⟨hq0, _⟩
        · exact (hxi hp0).elim
        · exact (hxi hp0).elim
        · exact hq0
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, sub_eq_zero.mpr hxj⟩⟩
    have hmul : (q - 1) * q ≤ (q - 1) * B 1 := Nat.mul_le_mul_left (q - 1) hq_le_B1
    have hpq_le : p * q ≤ (q - 1) * q := Nat.mul_le_mul_right q (by omega)
    omega
  · have hUA : U A := hAB.resolve_right hUB
    have hUC : U C := hBC.resolve_left hUB
    have hsf_qr : Squarefree (q * r) :=
      (Nat.squarefree_mul ((Nat.coprime_primes hq hr).mpr hqr)).mpr ⟨hq.squarefree, hr.squarefree⟩
    have hTc' : T.card = (q * r) * p ^ 2 := by rw [hTc]; ring
    obtain ⟨hSp, _, hdA⟩ := UniformAxis.solve N p hp hpN S T hd i hUA
    obtain ⟨hSr, _, hdC⟩ := UniformAxis.solve N r hr hrN S T hd k hUC
    change S.card = A 0 + (p - 1) * A 1 at hSp
    change S.card = C 0 + (r - 1) * C 1 at hSr
    have hq_dvd_A1 : q ∣ A 1 := by
      have h1 : p * q ∣ p * (p * A 1) := by rw [← hSc]; exact hdA p (q * r) hTc' hsf_qr
      have h2 : q ∣ p * A 1 := Nat.dvd_of_mul_dvd_mul_left hp.pos h1
      exact ((Nat.coprime_primes hq hp).mpr hpq.symm).dvd_of_dvd_mul_left h2
    have hq_dvd_C1 : q ∣ C 1 := by
      have h1 : p * q ∣ p * (r * C 1) := by rw [← hSc]; exact hdC p (q * r) hTc' hsf_qr
      have h2 : q ∣ r * C 1 := Nat.dvd_of_mul_dvd_mul_left hp.pos h1
      exact ((Nat.coprime_primes hq hr).mpr hqr).dvd_of_dvd_mul_left h2
    have hA1_pos : 0 < A 1 := by
      obtain ⟨x, hx, hxi⟩ := exists_ne_of_primitive hp hpN hd.1 hprim i
      have hne : (x.val : ZMod p) - i ≠ 0 := sub_ne_zero.mpr hxi
      rw [← hUA ((x.val : ZMod p) - i) 1 hne one_ne_zero]
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    have hC1_pos : 0 < C 1 := by
      obtain ⟨x, hx, hxk⟩ := exists_ne_of_primitive hr hrN hd.1 hprim k
      have hne : (x.val : ZMod r) - k ≠ 0 := sub_ne_zero.mpr hxk
      rw [← hUC ((x.val : ZMod r) - k) 1 hne one_ne_zero]
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    have hq_le_A1 : q ≤ A 1 := Nat.le_of_dvd hA1_pos hq_dvd_A1
    have hq_le_C1 : q ≤ C 1 := Nat.le_of_dvd hC1_pos hq_dvd_C1
    let armP := S.filter fun x => (x.val : ZMod p) ≠ i
    let armQ := S.filter fun x => (x.val : ZMod q) ≠ j
    let armR := S.filter fun x => (x.val : ZMod r) ≠ k
    have harmP : armP.card = (p - 1) * A 1 := by
      have h := card_arm_eq S i
      change armP.card + A 0 = S.card at h
      omega
    have harmR : armR.card = (r - 1) * C 1 := by
      have h := card_arm_eq S k
      change armR.card + C 0 = S.card at h
      omega
    have harmQ_pos : 0 < armQ.card := by
      obtain ⟨x, hx, hxj⟩ := exists_ne_of_primitive hq hqN hd.1 hprim j
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxj⟩⟩
    have hdisjPR : Disjoint armP armR := by
      rw [disjoint_left]
      intro x hxP hxR
      rcases haxes x (mem_filter.mp hxP).1 with ⟨hp0, _⟩ | ⟨hp0, _⟩ | ⟨_, hr0⟩
      · exact (mem_filter.mp hxP).2 hp0
      · exact (mem_filter.mp hxP).2 hp0
      · exact (mem_filter.mp hxR).2 hr0
    have hdisjPRQ : Disjoint (armP ∪ armR) armQ := by
      rw [disjoint_left]
      intro x hxPR hxQ
      rcases mem_union.mp hxPR with hxP | hxR
      · rcases haxes x (mem_filter.mp hxP).1 with ⟨hp0, _⟩ | ⟨hp0, _⟩ | ⟨hq0, _⟩
        · exact (mem_filter.mp hxP).2 hp0
        · exact (mem_filter.mp hxP).2 hp0
        · exact (mem_filter.mp hxQ).2 hq0
      · rcases haxes x (mem_filter.mp hxR).1 with ⟨_, hq0⟩ | ⟨_, hr0⟩ | ⟨hq0, _⟩
        · exact (mem_filter.mp hxQ).2 hq0
        · exact (mem_filter.mp hxR).2 hr0
        · exact (mem_filter.mp hxQ).2 hq0
    have hsub : armP ∪ armR ∪ armQ ⊆ S :=
      union_subset (union_subset (filter_subset _ S) (filter_subset _ S)) (filter_subset _ S)
    have hcard_sum : armP.card + armR.card + armQ.card ≤ S.card := by
      rw [← card_union_of_disjoint hdisjPR, ← card_union_of_disjoint hdisjPRQ]
      exact card_le_card hsub
    have hP_ge : (p - 1) * q ≤ armP.card := by
      rw [harmP]; exact Nat.mul_le_mul_left (p - 1) hq_le_A1
    have hR_ge : (r - 1) * q ≤ armR.card := by
      rw [harmR]; exact Nat.mul_le_mul_left (r - 1) hq_le_C1
    have hr_ge : q ≤ (r - 1) * q := by
      have : 1 ≤ r - 1 := by have := hr.two_le; omega
      simpa using Nat.mul_le_mul_right q this
    have hp_id : (p - 1) * q + q = p * q := by
      have : 1 ≤ p := hp.one_le
      zify [this]; ring
    omega

end SmallCube

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := SmallCube.finish
