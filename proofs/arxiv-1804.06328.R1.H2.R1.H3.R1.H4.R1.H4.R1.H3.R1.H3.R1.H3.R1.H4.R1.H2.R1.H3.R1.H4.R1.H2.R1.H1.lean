import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-!
# Intersecting triples from zero unit multiplicity

Modulo the largest prime we get three distinct projected values by
lifting the multiplier two. For three such points, a repeated pair of
first coordinates must occur. Two points agreeing in the first two
coordinates force a common center for all three lines.

Joint research with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace Axes
open OMA.S_arxiv_1804_06328 Finset
variable {N : ℕ} [NeZero N] {S : Finset (ZMod N)}

omit [NeZero N] in
private lemma split {p : ℕ} (hp : p.Prime) (d : p ∣ N)
    (hs : IsPrimitive S) {x : ZMod N} :
    ∃ t ∈ S, ZMod.castHom d (ZMod p) t ≠ ZMod.castHom d (ZMod p) x := by
  let f := ZMod.castHom d (ZMod p)
  let H := f.toAddMonoidHom.ker
  have proper : H ≠ ⊤ := by
    intro eq
    have mem : (1:ZMod N) ∈ H := by rw [eq]; trivial
    change f 1 = 0 at mem
    rw [map_one] at mem
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp mem)
  have bad := hs.1 H proper x
  push Not at bad
  obtain ⟨t,ht,ne⟩ := bad
  refine ⟨t,ht,fun h => ne ?_⟩
  change f (t-x) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr h

private lemma triple {r : ℕ} (hr : r.Prime) (big : 5 ≤ r) (d : r ∣ N)
    (non : S.Nonempty) (hs : IsPrimitive S)
    (orbit : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) :
    let f := ZMod.castHom d (ZMod r)
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c := by
  let f := ZMod.castHom d (ZMod r)
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨a,ha⟩ := non
  obtain ⟨b,hb,hb'⟩ := split hr d hs (x:=a)
  have ne : f a - f b ≠ 0 := sub_ne_zero.mpr hb'.symm
  have two : (2:ZMod r) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ):ZMod r) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have three : (3:ZMod r) ≠ 0 := by
    exact_mod_cast (show ((3:ℕ):ZMod r) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective d (Units.mk0 _ two)
  have u2 : f u = 2 := by
    rw [show f u = ↑(ZMod.unitsMap d u) from rfl,hu]
    rfl
  have v : 0 < nu S (↑u*(a-b)) := by
    rw [orbit]
    exact card_pos.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩
  obtain ⟨⟨c,e⟩,m⟩ := card_pos.mp v
  obtain ⟨m,ce⟩ := mem_filter.mp m
  obtain ⟨hc,he⟩ := mem_product.mp m
  have W : 2*(f a-f b)=f c-f e := by
    change ↑u*(a-b)=c-e at ce
    have H := congrArg f ce
    rwa [map_mul,u2,map_sub,map_sub] at H
  refine ⟨a,ha,b,hb,?_⟩
  by_contra! h
  have alt (x) (hx : x∈S) : f a=f x ∨ f b=f x := by
    by_cases w : f a=f x
    · exact .inl w
    exact .inr (h x hx hb'.symm w)
  rcases alt c hc with k|k <;> rcases alt e he with l|l <;> rw [← k,← l] at W
  · rw [sub_self] at W
    exact mul_ne_zero two ne W
  · exact ne (by linear_combination W)
  · apply mul_ne_zero three ne
    linear_combination W
  · rw [sub_self] at W
    exact mul_ne_zero two ne W

private lemma center {I A B C : Type} (f : I → A) (g : I → B) (h : I → C)
    (nonf : ∀ a, ∃ b, f b ≠ f a) (nong : ∀ a, ∃ b, g b ≠ g a)
    (pair : ∀ x y, f x=f y ∨ g x=g y ∨ h x=h y)
    (tri : ∃ a b c, h a ≠ h b ∧ h a ≠ h c ∧ h b ≠ h c) :
    ∃ x y z, ∀ i, (f i=x ∧ g i=y) ∨ (f i=x ∧ h i=z) ∨ (g i=y ∧ h i=z) := by
  have twin : ∃ a b, f a=f b ∧ g a=g b ∧ h a ≠ h b := by
    obtain ⟨a,b,c,ab,ac,bc⟩ := tri
    obtain ⟨d,hd⟩ := nonf a
    obtain ⟨e,he⟩ := nong a
    by_contra! bad
    have := bad a b
    have := bad a c
    have := bad b c
    have := pair e a
    have := pair e b
    have := pair e c
    have := pair d a
    have := pair d b
    have := pair d c
    have := pair a b
    have := pair a c
    have := pair b c
    clear nonf nong pair bad
    grind
  obtain ⟨a,b,fac,gac,hab⟩ := twin
  obtain ⟨c,hc⟩ := nonf a
  obtain ⟨d,hd⟩ := nong a
  have cover (i) : f i=f a ∨ g i=g a := by
    have := pair i a
    have := pair i b
    grind
  refine ⟨f a,g a,h c,fun i => ?_⟩
  grind

theorem solve : ∀ (N p q r a b c : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p<q → q<r →
    N=p^(a+1)*q^(b+1)*r^(c+1) → ∀ S : Finset (ZMod N), S.Nonempty → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=0 →
    ∃ (i : ZMod p) (j : ZMod q) (k : ZMod r), ∀ x ∈ S,
      ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k) := by
  intro N p q r a b c _ hp hq hr pq qr eq S non hs orbit zero
  have dp : p ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  have dq : q ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _
  have dr : r ∣ N := by
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have big : 5 ≤ r := by
    have := hp.two_le
    by_contra! h
    have v : r=4 := by omega
    rw [v] at hr
    norm_num at hr
  let f := ZMod.castHom dp (ZMod p)
  let g := ZMod.castHom dq (ZMod q)
  let h := ZMod.castHom dr (ZMod r)
  have pair (x y : ↥S) : f x=f y ∨ g x=g y ∨ h x=h y := by
    by_contra! w
    have cop {l : ℕ} (hl : l.Prime) (d : l ∣ N)
        (ne : ZMod.castHom d (ZMod l) x ≠ ZMod.castHom d (ZMod l) y) :
        (x.val-y.val).val.Coprime l := by
      apply Nat.Coprime.symm
      apply hl.coprime_iff_not_dvd.mpr
      intro div
      apply ne
      apply sub_eq_zero.mp
      rw [← map_sub,← ZMod.natCast_zmod_val (x.val-y.val),map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr div
    have hh : (x.val-y.val).val.Coprime N := (congrArg (Nat.Coprime (x.val-y.val).val) eq).mpr
      (Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
      ⟨(cop hp dp w.1).pow_right _,(cop hq dq w.2.1).pow_right _⟩,(cop hr dr w.2.2).pow_right _⟩)
    have hu : IsUnit (x.val-y.val) := by simpa using (ZMod.isUnit_iff_coprime _ _).mpr hh
    have nz : 0 < nu S 1 := by
      rw [← orbit hu.unit 1,mul_one,hu.unit_spec]
      exact card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨x.property,y.property⟩,rfl⟩⟩
    exact nz.ne' zero
  obtain ⟨x,hx,y,hy,z,hz,l,m,n⟩ := triple hr big dr non hs orbit
  have t := center (fun i : ↥S => f i) (fun i => g i) (fun i => h i)
    (fun i => by
      obtain ⟨u,hu,ne⟩ := split hp dp hs (x:=i)
      exact ⟨⟨u,hu⟩,ne⟩)
    (fun i => by
      obtain ⟨u,hu,ne⟩ := split hq dq hs (x:=i)
      exact ⟨⟨u,hu⟩,ne⟩)
    pair ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,l,m,n⟩
  obtain ⟨u,v,w,cov⟩ := t
  refine ⟨u,v,w,fun i hi => ?_⟩
  simpa only [f,g,h,ZMod.castHom_apply,ZMod.cast_eq_val] using cov ⟨i,hi⟩

end Axes

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := Axes.solve
