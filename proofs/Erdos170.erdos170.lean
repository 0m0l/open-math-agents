import FormalConjectures.ErdosProblems.«170»

/-!
# An array series for the restricted difference-basis constant

Problem: Erdos170.erdos170
Credit: @jgabel27 (AI-assisted, Codex)

The answer below is an exact series of nonnegative rational improvements,
followed by a square root. No limit of sparse-ruler numbers, no evaluations
of F and no perfect-ruler tests are needed to specify the terms.

For width w form binary arrays of height h+1, (h+1)^2 ≤ w. For each d < h,
a column pair (u,v) is usable when the row differences from ones in
column v to ones in column u include BOTH d and d+1. For this d the
usable column displacements must hit all residues modulo w. Different
d can use completely different witnesses. For each qualifying array with b ones, offer the price

      (b + 4 (floor(sqrt w) + 1))^2 / ((h+1) w).

For example take h=6, w=49 and D the union of {0,...,6} with the
multiples of 7. Each of D and its complement has full difference set
modulo 49 (the complement has size > 49/2). In columns from D use rows
{0,1,2,3,4}, and in all other columns use {0,4,5,6}. This passes using D
for d <= 3 and its complement for d = 4,5. No column covers all lags.

Starting at 16, take all price improvements at successive widths. If
b_i is the running bound just before width i, the answer is

      sqrt(16 - ∑_{i≥0} (b_i - b_{i+1})).

The nontrivial issue is why a single such array gives an eventual upper
bound for *all* lengths. We flatten it, tensor it with two Singer digit
sets at a tuned scale and repair the remaining tail. Conversely every
ruler generates an array by crossing it with one large Singer set. This
also proves convergence without assuming the Erdős–Gál limit theorem.
The formula is not a fast numerical evaluation or a new decimal bound.

Classical ingredient: J. Singer, A theorem in finite projective geometry
and some applications to number theory, Trans. AMS 43 (1938), 377–385.
The plane argument and the scale approximation are proved in this file.
-/
namespace Cylinder170

open Finset

def Covers (h : ℕ) (S : Finset ℕ) : Prop :=
  ∀ d : ℕ, d ≤ h → ∃ x ∈ S, ∃ y ∈ S, x = y + d

def Cyclic (w : ℕ) (D : Finset ℕ) : Prop :=
  (∀ x ∈ D, x < w) ∧ ∀ r : ℕ, r < w → ∃ x ∈ D, ∃ y ∈ D, x = (y + r) % w

/-- Rows run from 0 to h, columns from 0 to w-1. For each consecutive
pair of lags d,d+1, project the directed column pairs realizing both lags
onto their cyclic horizontal displacements. This must give all residues.
The witnessing column pair can change with both d and the residue. -/
def ArrayOK (h w : ℕ) (B : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ B, p.1 ≤ h ∧ p.2 < w) ∧
  ∀ d : ℕ, d < h → ∀ r : ℕ, r < w → ∃ u < w, ∃ v < w, u = (v + r) % w ∧
    ∀ t ∈ ({d,d+1} : Finset ℕ), ∃ a ≤ h, ∃ b ≤ h, (a,u) ∈ B ∧ (b,v) ∈ B ∧ a = b + t

instance (h w : ℕ) (B : Finset (ℕ × ℕ)) : Decidable (ArrayOK h w B) := by
  unfold ArrayOK; simp only [← Nat.lt_succ_iff, ← Finset.mem_range]; infer_instance

lemma of_ruler {n : ℕ} {S : Finset ℕ} (h : S ∈ Erdos170.PerfectRulersLengthN n) :
    (∀ x ∈ S, x ≤ n) ∧ Covers n S := by
  obtain ⟨hs, hr⟩ := mem_filter.mp h
  have b : ∀ x ∈ S, x ≤ n := fun x hx => Nat.le_of_lt_succ (mem_range.mp (mem_powerset.mp hs hx))
  refine ⟨b,fun d hd => ?_⟩
  obtain ⟨y, hy, x, hx, he⟩ := hr d (mem_range.mpr (by omega))
  by_cases hz : d = 0
  · exact ⟨x,hx,x,hx,by omega⟩
  exact ⟨x,hx,y,hy,by omega⟩

lemma optimal (n : ℕ) : ∃ S : Finset ℕ, S.card = Erdos170.F n ∧
    (∀ x ∈ S, x ≤ n) ∧ Covers n S := by
  have hm : Erdos170.F n ∈ (Erdos170.PerfectRulersLengthN n).image Finset.card := min'_mem _ _
  obtain ⟨S,hS,e⟩ := mem_image.mp hm
  exact ⟨S,e,of_ruler hS⟩

lemma cost_le {n : ℕ} {S : Finset ℕ} (b : ∀ x ∈ S, x ≤ n) (h : Covers n S) :
    Erdos170.F n ≤ S.card := by
  apply min'_le
  apply mem_image_of_mem
  refine mem_filter.mpr ⟨mem_powerset.mpr (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (b x hx))), ?_⟩
  intro k hk
  obtain ⟨x,hx,y,hy,e⟩ := h k (Nat.le_of_lt_succ (mem_range.mp hk))
  exact ⟨y,hy,x,hx,by omega⟩

lemma cylinder_prod {h w : ℕ} {S D : Finset ℕ}
    (b : ∀ x ∈ S, x ≤ h) (hs : Covers h S) (hd : Cyclic w D) : ArrayOK h w (S ×ˢ D) := by
  refine ⟨fun p hp => ⟨b _ (mem_product.mp hp).1, hd.1 _ (mem_product.mp hp).2⟩, ?_⟩
  intro d hdh r hr
  obtain ⟨u,hu,v,hv,e⟩ := hd.2 r hr
  refine ⟨u,hd.1 _ hu,v,hd.1 _ hv,e, fun t ht => ?_⟩
  simp only [mem_insert,mem_singleton] at ht
  obtain ⟨a,ha,c,hc,he⟩ := hs t (by omega)
  exact ⟨a,b a ha,c,b c hc,mk_mem_product ha hu,mk_mem_product hc hv,he⟩

def pack (w : ℕ) (B : Finset (ℕ × ℕ)) : Finset ℕ :=
  B.image (fun z => z.1 * w + z.2)

lemma pack_lt {h w : ℕ} {B : Finset (ℕ × ℕ)} (b : ∀ p ∈ B, p.1 ≤ h ∧ p.2 < w) :
    ∀ x ∈ pack w B, x < (h + 1) * w := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  have := Nat.mul_le_mul_right w (b p hp).1
  rw [Nat.add_mul, one_mul]
  exact Nat.add_lt_add_of_le_of_lt this (b p hp).2

lemma flatten {h w : ℕ} {B : Finset (ℕ × ℕ)} (hw : 0 < w) (b : ArrayOK h w B) :
    ∀ d : ℕ, d < h*w → ∃ x ∈ pack w B, ∃ y ∈ pack w B, x = y + d := by
  intro d hd
  have hl := (Nat.div_lt_iff_lt_mul hw).mpr hd
  have hr := Nat.mod_lt d hw
  obtain ⟨u,hu,v,hv,e,H⟩ := b.2 _ hl _ hr
  have dd : d % w + d / w * w = d := Nat.mod_add_div' d w
  by_cases hs : v + d % w < w
  · rw [Nat.mod_eq_of_lt hs] at e
    obtain ⟨a,_,c,_,ha,hc,he⟩ := H (d / w) (mem_insert_self _ _)
    refine ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hc,?_⟩
    change a*w+u = c*w+v+d
    rw [he, Nat.add_mul]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
    obtain ⟨a,_,c,_,ha,hc,he⟩ := H (d / w + 1) (by simp)
    refine ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hc,?_⟩
    change a*w+u = c*w+v+d
    rw [he, Nat.add_mul, Nat.add_mul, one_mul]; omega

lemma digit_step {k : ℕ} {D : Finset ℕ} (hk : 0 < k) (hd : Cyclic k D)
    (d : ℕ) : ∃ x ∈ D, ∃ y ∈ D, ∃ j ≤ d/k + 1, x + j*k = y + d := by
  have hr := Nat.mod_lt d hk
  obtain ⟨x,hx,y,hy,e⟩ := hd.2 _ hr
  have dd := Nat.mod_add_div' d k
  have yy := hd.1 y hy
  by_cases hs : y + d % k < k
  · rw [Nat.mod_eq_of_lt hs] at e
    exact ⟨x,hx,y,hy,d/k,by omega,by omega⟩
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
    refine ⟨x,hx,y,hy,d/k+1,le_rfl,?_⟩
    rw [Nat.add_mul, one_mul]; omega

lemma cyc_prod {w k : ℕ} {D E : Finset ℕ} (hw : 0 < w) (hk : 0 < k)
    (hd : Cyclic w D) (he : Cyclic k E) :
    Cyclic (w*k) (pack k (D ×ˢ E)) := by
  constructor
  · have h := pack_lt (h:=w-1) (w:=k) (B:=D ×ˢ E) (by
      intro p hp
      exact ⟨Nat.le_sub_one_of_lt (hd.1 _ (mem_product.mp hp).1),he.1 _ (mem_product.mp hp).2⟩)
    rwa [Nat.sub_add_cancel hw] at h
  intro d _
  obtain ⟨x,hx,y,hy,j,_,e⟩ := digit_step hk he d
  obtain ⟨u,hu,v,hv,ee⟩ := hd.2 _ (Nat.mod_lt j hw)
  refine ⟨_,mem_image_of_mem _ (mk_mem_product hu hx),
    _,mem_image_of_mem _ (mk_mem_product hv hy),?_⟩
  change u*k+x = (v*k+y+d) % (w*k)
  have hle : u*k+x < w*k := by
    have := Nat.mul_le_mul_right k (hd.1 u hu)
    rw [Nat.succ_mul] at this
    have := he.1 x hx
    omega
  apply Eq.trans (Nat.mod_eq_of_lt hle).symm
  change u*k+x ≡ v*k+y+d [MOD w*k]
  rw [show v*k+y+d = (v+j)*k+x by rw [Nat.add_mul]; omega]
  apply Nat.ModEq.add_right
  apply Nat.ModEq.mul_right'
  change u % w = (v+j) % w
  rw [Nat.mod_eq_of_lt (hd.1 u hu),ee,Nat.add_mod_mod]

lemma patch {n c m : ℕ} {S : Finset ℕ} (b : ∀ x ∈ S, x ≤ n)
    (hl : ∀ d : ℕ, d < c → ∃ x ∈ S, ∃ y ∈ S, x = y + d)
    (hu : n < c + m*m) (hm : 0 < m) : Erdos170.F n ≤ S.card + 2*m := by
  let L := (range m).image (fun i => min n i)
  let R := (range m).image (fun i => n - i*m)
  apply le_trans (cost_le (S:= S ∪ (L ∪ R)) ?_ ?_)
  · have ll : L.card ≤ m := card_image_le.trans_eq (card_range _)
    have rr : R.card ≤ m := card_image_le.trans_eq (card_range _)
    have h₁ := card_union_le S (L ∪ R)
    have h₂ := card_union_le L R
    omega
  · intro z hz
    rcases mem_union.mp hz with h|h
    · exact b _ h
    rcases mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact min_le_left _ _
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact Nat.sub_le _ _
  · intro d hd
    by_cases h : d < c
    · obtain ⟨x,hx,y,hy,e⟩ := hl d h
      exact ⟨x,mem_union_left _ hx,y,mem_union_left _ hy,e⟩
    have ht : (n-d)/m < m := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
    have hs := Nat.mod_lt (n-d) hm
    refine ⟨_,mem_union_right _ (mem_union_right L
      (mem_image_of_mem (fun i => n - i*m) (mem_range.mpr ht))),
      _,mem_union_right _ (mem_union_left R
        (mem_image_of_mem (fun i => min n i) (mem_range.mpr hs))),?_⟩
    have := Nat.mod_add_div' (n-d) m
    omega

lemma amplify {h w k n : ℕ} {B : Finset (ℕ × ℕ)} {D : Finset ℕ}
    (hw : 0 < w) (hk : 0 < k) (b : ArrayOK h w B) (hd : Cyclic k D)
    (lo : (h+1)*w*k ≤ n) (hi : n ≤ (h+2)*w*k) :
    Erdos170.F n ≤ B.card*D.card + 2*(Nat.sqrt (3*w*k)+1) := by
  let S := pack k (pack w B ×ˢ D)
  have hS : S.card ≤ B.card*D.card :=
    card_image_le.trans ((card_product _ _).le.trans (Nat.mul_le_mul_right _ card_image_le))
  apply le_trans _ (Nat.add_le_add hS (le_refl (2*(Nat.sqrt (3*w*k)+1))))
  apply patch (c:=(h*w-1)*k) _ _ _ (by omega)
  · intro x hx
    obtain ⟨⟨a,d⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hd'⟩ := mem_product.mp hp
    have he : a < (h+1)*w := pack_lt b.1 _ ha
    have hdk : d < k := hd.1 _ hd'
    have ha' := (Nat.mul_le_mul_right k he).trans lo
    change a*k+d ≤ n
    rw [Nat.succ_mul] at ha'; omega
  · intro d hdc
    obtain ⟨x,hx,y,hy,j,hj,e⟩ := digit_step hk hd d
    have hlt := (Nat.div_lt_iff_lt_mul hk).mpr hdc
    have hbound : h*w-1 < h*w := Nat.sub_lt (lt_of_lt_of_le (Nat.zero_lt_of_lt hlt) (Nat.sub_le _ _)) (by decide)
    obtain ⟨a,ha,c,hc,he⟩ := flatten hw b j (lt_of_le_of_lt (le_trans hj hlt) hbound)
    refine ⟨_,mem_image_of_mem _ (mk_mem_product ha hx),
      _,mem_image_of_mem _ (mk_mem_product hc hy),?_⟩
    change a*k+x = c*k+y+d
    rw [he, Nat.add_mul]; omega
  · have he := Nat.lt_succ_sqrt (3*w*k)
    have hh := Nat.mul_le_mul_right k (show h*w ≤ h*w-1+1 by omega)
    nlinarith [Nat.mul_le_mul_right k hw]

/- The Singer construction. In the cubic extension, two planes always
intersect nontrivially. We give the dimension argument by counting, and
use discrete logarithms modulo q²+q+1 to remove the scalar ambiguity. -/
def period (q : ℕ) := q^2 + q + 1

section Plane

variable {K L : Type} [Field K] [Field L]
variable (ι : K →+* L) (θ : L) (hθ : ∀ a, θ ≠ ι a)

def line (a b : K) : L := ι a + ι b * θ

include hθ in
lemma line_inj (a b : K) (h : line ι θ a b = 0) : a = 0 ∧ b = 0 := by
  unfold line at h
  by_cases hb : b = 0
  · subst b
    simp [map_eq_zero] at h
    exact ⟨h,rfl⟩
  · exfalso
    apply hθ (-a/b)
    rw [map_div₀, map_neg, eq_div_iff (((map_ne_zero ι).mpr hb))]
    rw [mul_comm]; exact eq_neg_of_add_eq_zero_right h

include hθ in
lemma common [Finite K] [Finite L] (hq : Nat.card L = Nat.card K ^ 3) (z : L) (hz : z ≠ 0) :
    ∃ a b c d : K, line ι θ a b ≠ 0 ∧ line ι θ a b = z * line ι θ c d := by
  let g (p : (K × K) × (K × K)) := line ι θ p.1.1 p.1.2 - z * line ι θ p.2.1 p.2.2
  have hn : ¬Function.Injective g := by
    intro h
    have hh := Nat.card_le_card_of_injective g h
    rw [Nat.card_prod, Nat.card_prod, hq] at hh
    have h₀ : 1 < Nat.card K := Finite.one_lt_card
    have hh' : Nat.card K ^ 3 < Nat.card K ^ 4 :=
      pow_lt_pow_right₀ h₀ (by decide)
    exact hh'.not_ge (by rw [show Nat.card K ^ 4 = Nat.card K * Nat.card K * (Nat.card K * Nat.card K) by ring]; exact hh)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨i,j⟩⟩,h,hne⟩ := hn
  have he : line ι θ (a-e) (b-f) = z * line ι θ (c-i) (d-j) := by
    simp only [g,line,map_sub] at h ⊢
    linear_combination h
  refine ⟨a-e,b-f,c-i,d-j,?_,he⟩
  intro h0
  have hg := (mul_eq_zero.mp (he.symm.trans h0)).resolve_left hz
  obtain ⟨ha,hb⟩ := line_inj ι θ hθ _ _ h0
  obtain ⟨hc,hd⟩ := line_inj ι θ hθ _ _ hg
  exact hne (Prod.ext (Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb))
    (Prod.ext (sub_eq_zero.mp hc) (sub_eq_zero.mp hd)))

lemma normalize_line [Fintype K] [DecidableEq L] (a b : K) (h : line ι θ a b ≠ 0) :
    ∃ x ∈ insert (1:L) (univ.image (fun t => ι t + θ)), x ≠ 0 ∧
      x ^ (Nat.card K - 1) = line ι θ a b ^ (Nat.card K - 1) := by
  have scalar (t : K) (ht : t ≠ 0) : ι t ^ (Nat.card K - 1) = 1 := by
    have hu := congrArg Units.val (pow_card_eq_one' (x := Units.mk0 t ht))
    rw [Nat.card_units, Units.val_pow_eq_pow_val] at hu
    have hpow : t ^ (Nat.card K - 1) = 1 := hu
    rw [← map_pow, hpow, map_one]
  by_cases hb : b = 0
  · subst b
    have ha : a ≠ 0 := by intro e; apply h; simp [line,e]
    exact ⟨1,mem_insert_self _ _,one_ne_zero,by simp only [line,map_zero,zero_mul,add_zero,scalar a ha,one_pow]⟩
  have e : line ι θ a b = ι b * (ι (a/b) + θ) := by
    have h' : ι b ≠ 0 := ((map_ne_zero ι).mpr hb)
    rw [line, map_div₀, mul_add, mul_div_cancel₀ _ h']
  refine ⟨ι (a/b) + θ, mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)), ?_, ?_⟩
  · intro hh; apply h; rw [e,hh,mul_zero]
  · rw [e,mul_pow,scalar b hb,one_mul]

end Plane

lemma singer (K L : Type) [Field K] [Field L] [Finite K] [Finite L] (ι : K →+* L)
    (hL : Nat.card L = Nat.card K ^ 3) :
    ∃ D : Finset ℕ, Cyclic (period (Nat.card K)) D ∧ D.card ≤ Nat.card K + 1 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let q := Nat.card K
  let m := period q
  have hq : 1 < q := Finite.one_lt_card
  have hm : 0 < m := Nat.succ_pos _
  have hn : ¬Function.Surjective ι := by
    intro h
    have hh := Nat.card_le_card_of_surjective ι h
    rw [hL] at hh
    exact (show q ^ 1 < q ^ 3 from pow_lt_pow_right₀ hq (by decide)).not_ge
      (by rw [pow_one]; exact hh)
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨θ,hθ⟩ := hn
  have ht : ∀ a, θ ≠ ι a := fun a => (hθ a).symm
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=Lˣ)
  have ho : orderOf g = m * (q - 1) := by
    have hgen : ∀ x : Lˣ, x ∈ Subgroup.zpowers g :=
      fun x => mem_powers_iff_mem_zpowers.mp (hg x)
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_units, hL]
    change q ^ 3 - 1 = (q ^ 2 + q + 1) * (q - 1)
    rw [Nat.mul_sub, mul_one]
    have e : (q^2+q+1)*q = q^3+q^2+q := by ring
    omega
  have hex : ∀ x : L, ∃ t : ℕ, x ≠ 0 → (g:L)^t = x := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0,fun h => (h hx).elim⟩
    obtain ⟨t,e⟩ := hg (Units.mk0 x hx)
    exact ⟨t,fun _ => by simpa using congrArg Units.val e⟩
  choose log hlog using hex
  let P := insert (1:L) (univ.image (fun t => ι t + θ))
  let D := P.image (fun x => log x % m)
  refine ⟨D, ⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact Nat.mod_lt _ hm
  · intro r _
    obtain ⟨a,b,c,d,hab,e⟩ := common ι θ ht hL ((g:L)^r) (pow_ne_zero _ g.ne_zero)
    have hcd : line ι θ c d ≠ 0 := fun h => hab (by rw [e,h,mul_zero])
    obtain ⟨x,hx,hx0,ex⟩ := normalize_line ι θ a b hab
    obtain ⟨y,hy,hy0,ey⟩ := normalize_line ι θ c d hcd
    have he : g ^ (log x * (q-1)) = g ^ ((log y+r)*(q-1)) := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, pow_mul, pow_mul (g:L) (log y+r), pow_add, hlog x hx0, hlog y hy0]
      rw [mul_pow,ex,ey,e,mul_pow,mul_comm]
    have hd := pow_eq_pow_iff_modEq.mp he
    rw [ho] at hd
    have hd' := Nat.ModEq.mul_right_cancel' (show q-1 ≠ 0 by omega) hd
    refine ⟨_,mem_image_of_mem (fun t => log t % m) hx,
      _,mem_image_of_mem (fun t => log t % m) hy,?_⟩
    rw [Nat.mod_add_mod]; exact hd'
  · apply card_image_le.trans
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add (card_image_le.trans_eq (by rw [card_univ, Nat.card_eq_fintype_card])) le_rfl

lemma at_power (p i : ℕ) [Fact p.Prime] (hi : 0 < i) :
    ∃ D : Finset ℕ, Cyclic (period (p ^ i)) D ∧ D.card ≤ p ^ i + 1 := by
  let K := GaloisField p i
  let L := FiniteField.Extension K p 3
  have h := singer K L (algebraMap K L) (FiniteField.natCard_extension K p 3)
  rwa [show Nat.card K = p^i from GaloisField.card p i hi.ne'] at h

/- Two multiplicatively independent prime powers supply all sufficiently
large scales, to arbitrary relative accuracy. No prime gap estimate is needed. -/
def scale (a b : ℕ) : ℝ := 2^a * 3^b

lemma scale_pos (a b : ℕ) : 0 < scale a b := by unfold scale; positivity

lemma scale_inj {i j a b : ℕ} (he : scale i b = scale j a) : i = j := by
  have he' : 2^i * 3^b = 2^j * 3^a := by unfold scale at he; exact_mod_cast he
  apply le_antisymm
  · have h : 2^i ∣ 2^j * 3^a := he' ▸ dvd_mul_right _ _
    have hc : Nat.Coprime (2^i) (3^a) := ((show Nat.Coprime 2 3 by decide).pow_left i).pow_right a
    by_contra! hlt
    exact (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hlt).not_ge (Nat.le_of_dvd (by positivity) (hc.dvd_mul_right.mp h))
  · have h : 2^j ∣ 2^i * 3^b := he'.symm ▸ dvd_mul_right _ _
    have hc : Nat.Coprime (2^j) (3^b) := ((show Nat.Coprime 2 3 by decide).pow_left j).pow_right b
    by_contra! hlt
    exact (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hlt).not_ge (Nat.le_of_dvd (by positivity) (hc.dvd_mul_right.mp h))

lemma small_step (c : ℝ) (hc : 1 < c) :
    ∃ a b u v : ℕ, 1 < scale a b / scale u v ∧ scale a b / scale u v < c := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt 3 hc
  have hbin (i : Fin (N+1)) :
      ∃ b : ℕ, ∃ r : Fin N, c^r.val ≤ (2:ℝ)^i.val / 3^b ∧
        (2:ℝ)^i.val / 3^b < c^(r.val+1) := by
    obtain ⟨b,hb,hb'⟩ := exists_nat_pow_near
      (show (1:ℝ) ≤ 2^i.val by exact one_le_pow₀ (by norm_num)) (show (1:ℝ) < 3 by norm_num)
    have h1 : 1 ≤ (2:ℝ)^i.val / 3^b := (one_le_div (by positivity)).mpr hb
    obtain ⟨r,hr,hr'⟩ := exists_nat_pow_near h1 hc
    have hlt : (2:ℝ)^i.val / 3^b < 3 := by
      rw [div_lt_iff₀ (by positivity),mul_comm]; rwa [pow_succ] at hb'
    have hne : r < N := by
      by_contra! hh
      exact (hr.trans_lt (hlt.trans hN)).not_ge (pow_le_pow_right₀ hc.le hh)
    exact ⟨b,⟨r,hne⟩,hr,hr'⟩
  choose b r h using hbin
  have key (i j : Fin (N+1)) (hr : r i = r j) : scale i.val (b j) < c * scale j.val (b i) := by
    have ha := (h i).2
    rw [hr,pow_succ,mul_comm] at ha
    have hh := ha.trans_le (mul_le_mul_of_nonneg_left (h j).1 (by linarith))
    unfold scale
    rw [← mul_div_assoc] at hh
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hh
    rwa [← mul_assoc]
  obtain ⟨i,j,hne,hr⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
  rcases lt_or_gt_of_ne (show scale i.val (b j) ≠ scale j.val (b i) from
    fun e => hne (Fin.ext (scale_inj e))) with hij|hij
  · exact ⟨_,_,_,_, (one_lt_div (scale_pos _ _)).mpr hij,
      (div_lt_iff₀ (scale_pos _ _)).mpr (key j i hr.symm)⟩
  · exact ⟨_,_,_,_, (one_lt_div (scale_pos _ _)).mpr hij,
      (div_lt_iff₀ (scale_pos _ _)).mpr (key i j hr)⟩

lemma mesh (c : ℝ) (hc : 1 < c) (B : ℕ) :
    ∃ T : ℝ, ∀ X : ℝ, T ≤ X → ∃ i j : ℕ,
      B ≤ i ∧ B ≤ j ∧ scale i j ≤ X ∧ X < scale i j * c := by
  obtain ⟨a,b,u,v,h1,h2⟩ := small_step c hc
  let z := scale a b / scale u v
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt 2 h1
  let T := scale B B * scale u v ^ J
  have hp : 0 < T := mul_pos (scale_pos _ _) (pow_pos (scale_pos _ _) _)
  refine ⟨T, fun X hX => ?_⟩
  obtain ⟨s,hs,hs'⟩ := exists_nat_pow_near ((one_le_div hp).mpr hX) (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ hp] at hs
  rw [div_lt_iff₀ hp, pow_succ] at hs'
  have hp' : 0 < (2:ℝ)^s * T := by positivity
  obtain ⟨t,ht,ht'⟩ := exists_nat_pow_near ((one_le_div hp').mpr hs) h1
  have htJ : t ≤ J := by
    by_contra! hn
    have hl : X / ((2:ℝ)^s*T) < 2 := (div_lt_iff₀ hp').mpr (by linarith)
    exact (ht.trans_lt (hl.trans hJ)).not_ge (pow_le_pow_right₀ h1.le hn.le)
  let i := s + B + a*t + u*(J-t)
  let j := B + b*t + v*(J-t)
  have eq : scale i j = z^t * (2^s*T) := by
    dsimp only [T,z]
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero t (scale_pos _ _).ne')]
    conv_rhs => rw [show J = t + (J-t) from (Nat.add_sub_of_le htJ).symm]
    simp only [scale,i,j,pow_add,pow_mul,mul_pow]
    ring
  refine ⟨i,j,by unfold i; omega,by unfold j; omega,?_,?_⟩
  · rw [eq]; exact (le_div_iff₀ hp').mp ht
  · rw [eq, mul_right_comm]
    rw [div_lt_iff₀ hp', pow_succ] at ht'
    exact ht'.trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2 (pow_pos (by linarith) _)) hp')

/-- The scale estimate used below controls the square of the *number*
of digits, as well as the period, without a loss in the final ratio. -/
lemma fit {A L : ℕ} (hA : 0 < A) (hAL : A < L)
    (tower : ∀ (p i : ℕ) [Fact p.Prime], 0 < i →
      ∃ D : Finset ℕ, Cyclic (period (p ^ i)) D ∧ D.card ≤ p ^ i + 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, ∃ D : Finset ℕ, 0 < k ∧ Cyclic k D ∧
      A*k ≤ n ∧ n ≤ L*k ∧ ∃ M : ℕ, k ≤ M^2 ∧ D.card ≤ M ∧ A*M^2 ≤ n := by
  have ha : 0 < (A:ℝ) := by exact_mod_cast hA
  have hl : (A:ℝ) < L := by exact_mod_cast hAL
  have hl' : 0 < (L:ℝ) := ha.trans hl
  obtain ⟨c,cp,hc1,hcl⟩ := exists_pow_btwn (n:=8) (by decide)
    ((one_lt_div ha).mpr hl) (div_pos hl' ha)
  have hc : 1 < c := lt_of_pow_lt_pow_left₀ 8 cp.le (by rwa [one_pow])
  obtain ⟨B,hB⟩ := pow_unbounded_of_one_lt (1/(c-1)) (by norm_num : (1:ℝ) < 2)
  obtain ⟨T,hT⟩ := mesh c hc (B+1)
  obtain ⟨N,hN⟩ := exists_nat_gt ((L:ℝ)*T^2)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (L:ℝ)*T^2 < n := hN.trans_le (by exact_mod_cast hn)
  have nx : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn'
  obtain ⟨Y,hy,hy₁,hy₂⟩ := exists_pow_btwn (n:=2) (by decide)
    (show (n:ℝ)/L < c^2*(n/L) from
      lt_mul_of_one_lt_left (div_pos nx hl') (one_lt_pow₀ hc (by decide))) (by positivity)
  -- Use a finer mesh at the bottom of the interval.
  have ty : T < Y := lt_of_pow_lt_pow_left₀ 2 hy.le (lt_trans
    ((lt_div_iff₀ hl').mpr (by rwa [mul_comm])) hy₁)
  obtain ⟨i,j,hi,hj,hs,hs'⟩ := hT (Y*c) (ty.le.trans (le_mul_of_one_le_right hy.le hc.le))
  have ys : Y < scale i j := lt_of_mul_lt_mul_right hs' cp.le
  let p := 2^i
  let q := 3^j
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨D,hD,dD⟩ := tower 2 i (by omega)
  obtain ⟨E,hE,dE⟩ := tower 3 j (by omega)
  have hpk : 0 < period p := Nat.succ_pos _
  have hqk : 0 < period q := Nat.succ_pos _
  let k := period p * period q
  let S := pack (period q) (D ×ˢ E)
  have hsc : scale i j = (p:ℝ)*q := by simp [scale,p,q]
  have bound (r : ℕ) (hr : (2:ℝ)^B ≤ r) : (r:ℝ)+1 ≤ c*r := by
    have hh := (div_lt_iff₀ (by linarith : 0 < c-1)).mp (hB.trans_le hr)
    linarith
  have hbp : (p:ℝ)+1 ≤ c*p := bound p (by
    simp only [p,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by omega))
  have hbq : (q:ℝ)+1 ≤ c*q := bound q (by
    simp only [q,Nat.cast_pow,Nat.cast_ofNat]
    exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) B).trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  have upper : (A:ℝ)*(((p:ℝ)+1)*(q+1))^2 ≤ n := by
    calc
      _ ≤ (A:ℝ)*((c*p)*(c*q))^2 := by gcongr
      _ = (A:ℝ)*c^4*(scale i j)^2 := by rw [hsc]; ring
      _ ≤ (A:ℝ)*c^4*(Y*c)^2 := by have := scale_pos i j; gcongr
      _ = (A:ℝ)*c^6*Y^2 := by ring
      _ ≤ (A:ℝ)*c^6*(c^2*(n/L)) := by gcongr
      _ = (c^8*A)*((n:ℝ)/L) := by ring
      _ ≤ (L:ℝ)*((n:ℝ)/L) := by
        exact mul_le_mul_of_nonneg_right ((lt_div_iff₀ ha).mp hcl).le (by positivity)
      _ = n := mul_div_cancel₀ _ hl'.ne'
  have upper' : A*((p+1)*(q+1))^2 ≤ n := by exact_mod_cast upper
  have boundK : k ≤ ((p+1)*(q+1))^2 := by
    unfold k period
    rw [mul_pow]
    exact Nat.mul_le_mul (by nlinarith) (by nlinarith)
  refine ⟨k,S,Nat.mul_pos hpk hqk,cyc_prod hpk hqk hD hE,
    (Nat.mul_le_mul_left _ boundK).trans upper',?_,?_⟩
  · have hy' := hy₁.trans (pow_lt_pow_left₀ ys hy.le (by decide : (2:ℕ) ≠ 0))
    rw [hsc,div_lt_iff₀ hl',mul_comm _ (L:ℝ)] at hy'
    have hy'' : n < L*(p*q)^2 := by exact_mod_cast hy'
    apply le_trans hy''.le
    unfold k period
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  · have hS : S.card ≤ (p+1)*(q+1) :=
      card_image_le.trans ((card_product D E).le.trans (Nat.mul_le_mul dD dE))
    exact ⟨_,boundK,hS,upper'⟩

def weight (w : ℕ) (B : Finset (ℕ × ℕ)) := B.card + 4*(Nat.sqrt w+1)

noncomputable def price (h w : ℕ) (B : Finset (ℕ × ℕ)) : ℝ :=
  ((weight w B : ℝ)^2) / (((h:ℝ)+1)*w)

noncomputable def sqRatio (n : ℕ) : ℝ := (Erdos170.F n : ℝ)^2 / n

lemma repair_cost {w k M : ℕ} (hk : 0 < k) (hm : k ≤ M^2) :
    2*(Nat.sqrt (3*w*k)+1) ≤ 4*(Nat.sqrt w+1)*M := by
  have he : 3*w*k < (2*(Nat.sqrt w+1)*M)^2 := by
    calc
      _ ≤ 3*w*M^2 := Nat.mul_le_mul_left _ hm
      _ < (2*(Nat.sqrt w+1))^2 * M^2 :=
        Nat.mul_lt_mul_of_pos_right (by nlinarith [Nat.lt_succ_sqrt' w]) (hk.trans_le hm)
      _ = _ := (mul_pow _ _ _).symm
  have := Nat.sqrt_lt'.mpr he
  exact (Nat.mul_le_mul_left 2 this).trans_eq (by ring)

lemma price_bound {h w : ℕ} {B : Finset (ℕ × ℕ)} (hw : 0 < w) (hb : ArrayOK h w B)
    (tower : ∀ (p i : ℕ) [Fact p.Prime], 0 < i →
      ∃ D : Finset ℕ, Cyclic (period (p ^ i)) D ∧ D.card ≤ p ^ i + 1) :
    ∀ᶠ n : ℕ in Filter.atTop, sqRatio n ≤ price h w B := by
  have ha : 0 < (h+1)*w := by positivity
  have hl : (h+1)*w < (h+2)*w := Nat.mul_lt_mul_of_pos_right (by omega) hw
  obtain ⟨N,hN⟩ := fit ha hl tower
  apply Filter.eventually_atTop.2
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨k,D,hk,hD,lo,hi,M,hkM,hdM,hM⟩ := hN n hn
  have hp : 0 < n := (Nat.mul_pos ha hk).trans_le lo
  have he : Erdos170.F n ≤ weight w B * M := by
    rw [weight,add_mul]
    exact (amplify hw hk hb hD lo hi).trans (Nat.add_le_add
      (Nat.mul_le_mul_left B.card hdM) (repair_cost hk hkM))
  have hb' : Erdos170.F n ^ 2 * ((h+1)*w) ≤ weight w B ^ 2 * n := by
    calc
      _ ≤ (weight w B * M)^2 * ((h+1)*w) := by gcongr
      _ = weight w B ^ 2 * ((h+1)*w*M^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hM
  unfold sqRatio price
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hb'

lemma product_price {n q : ℕ} {S D : Finset ℕ} (hs : S.card = Erdos170.F n)
    (hc : D.card ≤ q+1) (hi : Erdos170.F n + 4 ≤ q) :
    price n (period q) (S ×ˢ D) ≤ ((Erdos170.F n : ℝ)+5)^2 / (n+1) := by
  have hp : 0 < period q := Nat.succ_pos _
  have e : Nat.sqrt (period q) = q := by
    symm
    apply Nat.eq_sqrt'.mpr
    unfold period
    constructor <;> nlinarith
  have he : weight (period q) (S ×ˢ D) ≤ (Erdos170.F n + 5)*q := by
    rw [weight,card_product,hs,e]
    have hdc : D.card ≤ q+1 := hc
    have := Nat.mul_le_mul_left (Erdos170.F n) hdc
    linarith
  have hb : weight (period q) (S ×ˢ D)^2 * (n+1) ≤
      (Erdos170.F n + 5)^2 * ((n+1)*period q) := by
    apply (Nat.mul_le_mul_right (n+1) (Nat.pow_le_pow_left he 2)).trans
    rw [mul_pow,mul_assoc,mul_comm (q^2)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold period; omega))
  rw [price, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hb

lemma reverse_price (n : ℕ)
    (tower : ∀ (p i : ℕ) [Fact p.Prime], 0 < i →
      ∃ D : Finset ℕ, Cyclic (period (p ^ i)) D ∧ D.card ≤ p ^ i + 1) :
    ∃ w : ℕ, ∃ B : Finset (ℕ × ℕ), (n+1)^2 ≤ w ∧ ArrayOK n w B ∧
      price n w B ≤ ((Erdos170.F n : ℝ)+5)^2 / (n+1) := by
  obtain ⟨S,hs,b,hs'⟩ := optimal n
  let i := n + Erdos170.F n + 5
  let q := 2^i
  have hi : i < q := Nat.lt_two_pow_self
  have hq : n+1 ≤ q := by unfold i at hi; omega
  have hw : (n+1)^2 ≤ period q :=
    (Nat.pow_le_pow_left hq 2).trans (by unfold period; omega)
  obtain ⟨D,hD,hc⟩ := tower 2 i (by unfold i; omega)
  refine ⟨period q,S ×ˢ D,hw,cylinder_prod b hs' hD,?_⟩
  apply product_price hs hc
  unfold i at hi
  omega

/- The coefficients. Only finite binary arrays and rational arithmetic
enter the finite stages. The initial upper bound 16 comes from a sparse
grid of step floor(sqrt n)+1 and a consecutive interval. -/
def boards (w : ℕ) : Finset (ℕ × Finset (ℕ × ℕ)) :=
  (range (w+1) ×ˢ (range (w+1) ×ˢ range w).powerset).filter
    (fun z => (z.1+1)^2 ≤ w ∧ ArrayOK z.1 w z.2)

noncomputable def menu (w : ℕ) : Finset ℝ :=
  insert 16 ((boards w).image (fun z => price z.1 w z.2))

noncomputable def stage (w : ℕ) : ℝ :=
  (menu w).min' ⟨16, mem_insert_self _ _⟩

noncomputable def bound : ℕ → ℝ
  | 0 => 16
  | n+1 => min (bound n) (stage n)

lemma stage_le {h w : ℕ} {B : Finset (ℕ × ℕ)}
    (hs : (h+1)^2 ≤ w) (hb : ArrayOK h w B) : stage w ≤ price h w B := by
  have hle : h ≤ w := by nlinarith
  have hm : (h,B) ∈ boards w := by
    refine mem_filter.mpr ⟨mk_mem_product (mem_range.mpr (by omega)) (mem_powerset.mpr ?_),hs,hb⟩
    intro p hp
    obtain ⟨ha,hb'⟩ := hb.1 p hp
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr hb'⟩
  exact min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨(h,B),hm,rfl⟩) : price h w B ∈ menu w)

lemma alternatives (w : ℕ) : stage w = 16 ∨ ∃ h : ℕ, ∃ B : Finset (ℕ × ℕ),
    (h+1)^2 ≤ w ∧ ArrayOK h w B ∧ stage w = price h w B := by
  have hm : stage w ∈ menu w := min'_mem _ _
  rcases mem_insert.mp hm with e|h
  · exact .inl e
  obtain ⟨⟨i,B⟩,hi,e⟩ := mem_image.mp h
  exact .inr ⟨i,B,(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2,e.symm⟩

lemma bound_nn (n : ℕ) : 0 ≤ bound n := by
  induction n with
  | zero => simp [bound]
  | succ n ih =>
    rw [bound]
    apply le_min ih
    rcases alternatives n with h|⟨a,B,_,_,e⟩
    · rw [h]; norm_num
    · rw [e, price]; positivity

lemma decreasing : Antitone bound :=
  antitone_nat_of_succ_le (fun n => by rw [bound]; exact min_le_left _ _)

lemma start : ∀ᶠ n : ℕ in Filter.atTop, sqRatio n ≤ 16 := by
  refine Filter.eventually_atTop.2 ⟨1,fun n hn => ?_⟩
  have he : Erdos170.F n ≤ 2*(Nat.sqrt n + 1) := by
    simpa using patch (n:=n) (c:=0) (S:=∅) (by simp) (by simp)
      (by simpa using Nat.lt_succ_sqrt n) (by omega)
  have hs : 0 < n.sqrt := Nat.sqrt_pos.mpr hn
  have h : Erdos170.F n ^ 2 ≤ 16 * n := by nlinarith [Nat.sqrt_le' n]
  rw [sqRatio,div_le_iff₀ (by exact_mod_cast hn)]
  exact_mod_cast h

lemma eventual_bound
    (tower : ∀ (p i : ℕ) [Fact p.Prime], 0 < i →
      ∃ D : Finset ℕ, Cyclic (period (p ^ i)) D ∧ D.card ≤ p ^ i + 1)
    (m : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, sqRatio n ≤ bound m := by
  induction m with
  | zero => exact start
  | succ m ih =>
    have aux : ∀ᶠ n : ℕ in Filter.atTop, sqRatio n ≤ stage m := by
      rcases alternatives m with e|⟨a,B,hs,hb,e⟩
      · rw [e]; exact start
      · rw [e]; exact price_bound ((show 0 < (a+1)^2 by positivity).trans_le hs) hb tower
    rw [bound]
    exact (ih.and aux).mono (fun _ h => le_min h.1 h.2)

open Filter Topology

/-- The terms are nonnegative and their partial sums are at most 16. -/
lemma sum_cert : HasSum (fun n => bound n - bound (n+1)) (16 - ⨅ n, bound n) := by
  have hb : BddBelow (Set.range bound) := ⟨0,by rintro _ ⟨i,rfl⟩; exact bound_nn i⟩
  have hh : ∀ n, ∑ i ∈ range n, (bound i - bound (i+1)) = 16 - bound n := by
    intro n
    induction n with
    | zero => simp [bound]
    | succ n ih => rw [sum_range_succ,ih]; ring
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun i => sub_nonneg.mpr (decreasing (Nat.le_succ i))) _).mpr
  simp_rw [hh]
  exact tendsto_const_nhds.sub (tendsto_atTop_ciInf decreasing hb)

end Cylinder170

noncomputable def OMA.answer : ℝ :=
  Real.sqrt (16 - ∑' i : ℕ, (Cylinder170.bound i - Cylinder170.bound (i+1)))

namespace Cylinder170

open Filter Topology Finset

lemma identified : OMA.answer = Real.sqrt (⨅ i, bound i) := by
  rw [OMA.answer, sum_cert.tsum_eq, sub_sub_cancel]

lemma upper_at {x : ℝ} (hx : OMA.answer < x) :
    ∀ᶠ n : ℕ in atTop, (Erdos170.F n : ℝ) / Real.sqrt n < x := by
  have hb : BddBelow (Set.range bound) := ⟨0,by rintro _ ⟨i,rfl⟩; exact bound_nn i⟩
  rw [identified] at hx
  have ha : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) hx
  have hl := (Real.sqrt_lt' ha).mp hx
  obtain ⟨m,hm⟩ := (ciInf_lt_iff hb).mp hl
  apply (eventual_bound at_power m).mono
  intro n hn
  apply lt_of_pow_lt_pow_left₀ 2 ha.le
  rw [div_pow, Real.sq_sqrt (by positivity)]
  exact hn.trans_lt hm

lemma lower_at {x : ℝ} (hx : x < OMA.answer) :
    ∀ᶠ n : ℕ in atTop, x < (Erdos170.F n : ℝ) / Real.sqrt n := by
  have hb : BddBelow (Set.range bound) := ⟨0,by rintro _ ⟨i,rfl⟩; exact bound_nn i⟩
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have he := hs.eventually (eventually_gt_atTop (5/(OMA.answer-x)))
  apply (he.and (eventually_gt_atTop (0:ℕ))).mono
  rintro n ⟨hn,hn'⟩
  have hn0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn')
  obtain ⟨w,B,hw,hB,hcost⟩ := reverse_price n at_power
  have hmin : (⨅ i, bound i) ≤ ((Erdos170.F n:ℝ)+5)^2 / (n+1) := by
    apply le_trans (ciInf_le hb (w+1))
    rw [bound]
    exact (min_le_right _ _).trans ((stage_le hw hB).trans hcost)
  have hq : OMA.answer ≤ ((Erdos170.F n:ℝ)+5) / Real.sqrt n := by
    rw [identified, Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt (by positivity)]
    exact hmin.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
  rw [div_lt_iff₀ (sub_pos.mpr hx)] at hn
  rw [le_div_iff₀ hn0] at hq
  rw [lt_div_iff₀ hn0]
  linarith

end Cylinder170

theorem OMA.solution : Erdos170.erdos170.answer = OMA.answer → type_of% @Erdos170.erdos170 := by
  intro h
  rw [h]
  exact tendsto_order.mpr ⟨fun _ => Cylinder170.lower_at, fun _ => Cylinder170.upper_at⟩
