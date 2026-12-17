import OMAReductions.R_oeis_a368207_R1

/-!
Proof of OEIS A368207, contributed by @CubeJerry.

The new counting argument classifies all sublattices of Z² of index n.
Each Bacher representation gives a unique standard black basis. A reflected
white family has the same cardinality. Their intersection is counted by axis
bases; lattices outside both families are characterized by diagonal minima
for the maximum-coordinate norm. The resulting divisor identity proves all
registered conjectures, including the prime-power formulas and the limit.

The argument uses the balanced-basis uniqueness lemma from desk note #151612.
The implication from the divisor identity and divisor-count limit to the
registered conjectures is adapted from reduction PR #31996:
https://github.com/lefttosolve2/open-math-agents/pull/31996
Both earlier contributions are credited; the q73 all-index counting
identity and a proof of the divisor-count limit are supplied here.

Mathematical context: Roland Bacher, arXiv:2210.07657, and
https://oeis.org/A368207. The conjectures are due to Pontus von Brömssen
and Chai Wah Wu.
-/

/- A368207LatticeDefs -/

namespace A368207Lattice

abbrev V := ℤ × ℤ

def lin (u v : V) (k l : ℤ) : V :=
  (k * u.1 + l * v.1, k * u.2 + l * v.2)

def det (u v : V) : ℤ := u.1 * v.2 - u.2 * v.1

def span (u v : V) : Set V := {w | ∃ k l : ℤ, w = lin u v k l}

def q77 (w : V) : ℕ := max w.1.natAbs w.2.natAbs

def q75 (L : Set V) (w : V) : Prop :=
  w ∈ L ∧ w ≠ (0, 0) ∧ ∀ z ∈ L, z ≠ (0, 0) → q77 w ≤ q77 z

def q68 (a b c d : ℤ) : Prop :=
  0 ≤ c ∧ 0 ≤ d ∧ c < a ∧ d < a ∧ c < b ∧ d < b

def q80 (L : Set V) : Prop :=
  ∃ a b c d : ℤ, q68 a b c d ∧ span (a, c) (-d, b) = L

def q79 (L : Set V) : Prop :=
  ∃ a b c d : ℤ, q68 a b c d ∧ span (a, -c) (d, b) = L

def q66 (w : V) : Prop := w.1.natAbs = w.2.natAbs

def q70 (w : V) : V := (w.1, -w.2)

def q76 (w : V) : V := (w.2, -w.1)

@[simp] theorem lin_one_zero (u v : V) : lin u v 1 0 = u := by
  rcases u with ⟨x,y⟩
  simp [lin]

@[simp] theorem lin_zero_one (u v : V) : lin u v 0 1 = v := by
  rcases v with ⟨x,y⟩
  simp [lin]

theorem q35 (u v : V) : u ∈ span u v := ⟨1, 0, by simp⟩
theorem q16 (u v : V) : v ∈ span u v := ⟨0, 1, by simp⟩

theorem q71 (u v : V) (a b c d : ℤ) :
    det (lin u v a b) (lin u v c d) = (a * d - b * c) * det u v := by
  simp only [lin, det]
  ring

theorem q72 (u v : V) (a b c d k l : ℤ) :
    lin (lin u v a b) (lin u v c d) k l =
      lin u v (k * a + l * c) (k * b + l * d) := by
  apply Prod.ext <;> simp only [lin] <;> ring

theorem q52 (u v : V) (a b c d : ℤ) (h : a * d - b * c = 1) :
    span (lin u v a b) (lin u v c d) = span u v := by
  ext w
  constructor
  · rintro ⟨k,l,rfl⟩
    exact ⟨k*a+l*c,k*b+l*d,q72 u v a b c d k l⟩
  · rintro ⟨k,l,rfl⟩
    refine ⟨d*k-c*l,-b*k+a*l,?_⟩
    rw [q72]
    have h₁ : (d*k-c*l)*a+(-b*k+a*l)*c=k := by
      calc
        _ = k*(a*d-b*c) := by ring
        _ = k := by rw [h]; ring
    have h₂ : (d*k-c*l)*b+(-b*k+a*l)*d=l := by
      calc
        _ = l*(a*d-b*c) := by ring
        _ = l := by rw [h]; ring
    rw [h₁,h₂]

end A368207Lattice

/- A368207HNF -/

namespace A368207Lattice

def q74 (n : ℕ) :=
  {L : Set V // ∃ u v : V, span u v = L ∧ det u v = (n : ℤ)}

lemma u0 {u v U W : V}
    (h : span u v ⊆ span U W) : det U W ∣ det u v := by
  obtain ⟨a,b,hu⟩ := h (q35 u v)
  obtain ⟨c,d,hv⟩ := h (q16 u v)
  refine ⟨a*d-b*c, ?_⟩
  rw [hu,hv,q71]
  ring

lemma z0 {u v U W : V} (h : span u v = span U W)
    (huv : 0 ≤ det u v) (hUW : 0 ≤ det U W) : det u v = det U W := by
  exact Int.dvd_antisymm huv hUW
    (u0 h.symm.subset) (u0 h.subset)

lemma q57 (u v : V) (hn : 0 < det u v) :
    ∃ h r g : ℤ, 0 < h ∧ 0 < g ∧ 0 ≤ r ∧ r < h ∧
      h * g = det u v ∧ span (h,0) (r,g) = span u v := by
  rcases u with ⟨x,y⟩
  rcases v with ⟨z,w⟩
  let g : ℤ := Int.gcd y w
  have hg : 0 < g := by
    have hgz : Int.gcd y w ≠ 0 := by
      intro h
      obtain ⟨hy,hw⟩ := Int.gcd_eq_zero_iff.mp h
      simp [det,hy,hw] at hn
    dsimp [g]
    exact_mod_cast Nat.pos_of_ne_zero hgz
  obtain ⟨c,hc⟩ := Int.gcd_dvd_left y w
  obtain ⟨d,hd⟩ := Int.gcd_dvd_right y w
  change y = g*c at hc
  change w = g*d at hd
  let A := Int.gcdA y w
  let B := Int.gcdB y w
  have hbez : g = y*A+w*B := Int.gcd_eq_gcd_ab y w
  have hunit : d*B-(-c)*A=1 := by
    apply mul_left_cancel₀ hg.ne'
    calc
      g*(d*B-(-c)*A) = y*A+w*B := by rw [hc,hd]; ring
      _ = g*1 := by rw [←hbez]; ring
  let h : ℤ := d*x-c*z
  let s : ℤ := A*x+B*z
  have hfirst : lin (x,y) (z,w) d (-c) = (h,0) := by
    apply Prod.ext <;> simp only [lin,h]
    · ring
    · rw [hc,hd]; ring
  have hsecond : lin (x,y) (z,w) A B = (s,g) := by
    apply Prod.ext
    · rfl
    · simpa only [lin,mul_comm] using hbez.symm
  have hspan : span (h,0) (s,g) = span (x,y) (z,w) := by
    simpa only [hfirst,hsecond] using q52 (x,y) (z,w) d (-c) A B hunit
  have hdet : h*g=det (x,y) (z,w) := by
    dsimp [h,det]
    rw [hc,hd]
    ring
  have hh : 0 < h := by
    have hprod : 0 < h*g := by rw [hdet]; exact hn
    rcases mul_pos_iff.mp hprod with hp | hp
    · exact hp.1
    · linarith [hp.2]
  let r := s % h
  have hreduced : lin (h,0) (s,g) (-(s/h)) 1 = (r,g) := by
    apply Prod.ext
    · dsimp [lin,r]
      have he := Int.ediv_mul_add_emod s h
      linarith
    · simp [lin]
  refine ⟨h,r,g,hh,hg,Int.emod_nonneg _ hh.ne',Int.emod_lt_of_pos _ hh,hdet,?_⟩
  calc
    span (h,0) (r,g) = span (h,0) (s,g) := by
      simpa only [lin_one_zero,hreduced] using
        q52 (h,0) (s,g) 1 0 (-(s/h)) 1 (by norm_num)
    _ = span (x,y) (z,w) := hspan

lemma q60 {h r g H R G : ℤ}
    (hh : 0 < h) (hg : 0 < g) (hr : 0 ≤ r) (hrh : r < h)
    (hH : 0 < H) (hG : 0 < G) (hR : 0 ≤ R) (hRH : R < H)
    (heq : span (h,0) (r,g) = span (H,0) (R,G)) :
    h = H ∧ r = R ∧ g = G := by
  have horizontal {a b c A B C : ℤ} (hC : C ≠ 0)
      (hs : span (a,0) (b,c) ⊆ span (A,0) (B,C)) : A ∣ a := by
    obtain ⟨k,l,hkl⟩ := hs (q35 (a,0) (b,c))
    have hy := congrArg Prod.snd hkl
    simp only [lin,mul_zero,zero_add] at hy
    have hl : l=0 := (mul_eq_zero.mp hy.symm).resolve_right hC
    refine ⟨k,?_⟩
    have hx := congrArg Prod.fst hkl
    simpa [lin,hl,mul_comm] using hx
  have hheq : h=H := Int.dvd_antisymm hh.le hH.le
    (horizontal hg.ne' heq.symm.subset) (horizontal hG.ne' heq.subset)
  have vertical {a b c A B C : ℤ}
      (hs : span (a,0) (b,c) ⊆ span (A,0) (B,C)) : C ∣ c := by
    obtain ⟨k,l,hkl⟩ := hs (q16 (a,0) (b,c))
    refine ⟨l,?_⟩
    have hy := congrArg Prod.snd hkl
    simpa only [lin,mul_zero,zero_add,mul_comm] using hy
  have hgeq : g=G := Int.dvd_antisymm hg.le hG.le
    (vertical heq.symm.subset) (vertical heq.subset)
  obtain ⟨k,l,hkl⟩ := heq.subset (q16 (h,0) (r,g))
  have hy := congrArg Prod.snd hkl
  simp only [lin,mul_zero,zero_add,←hgeq] at hy
  have hl : l=1 := by nlinarith
  have hx := congrArg Prod.fst hkl
  simp only [lin,hl,one_mul,←hheq] at hx
  have hm := congrArg (fun t : ℤ => t % h) hx
  have hRmod : R % h = R := Int.emod_eq_of_lt hR (hheq ▸ hRH)
  have hrmod : r % h = r := Int.emod_eq_of_lt hr hrh
  simp [Int.add_emod,Int.mul_emod,hrmod,hRmod] at hm
  exact ⟨hheq,hm,hgeq⟩

lemma q46 {n : ℕ} (hn : 0 < n) (L : q74 n) :
    ∃ h r g : ℤ, 0 < h ∧ 0 < g ∧ 0 ≤ r ∧ r < h ∧
      h*g=(n:ℤ) ∧ span (h,0) (r,g)=L.val := by
  obtain ⟨u,v,huv,hdet⟩ := L.property
  have hp : 0 < det u v := by rw [hdet]; exact_mod_cast hn
  obtain ⟨h,r,g,hh,hg,hr,hrh,he,hspan⟩ := q57 u v hp
  exact ⟨h,r,g,hh,hg,hr,hrh,he.trans hdet,hspan.trans huv⟩

end A368207Lattice

/- A368207LatticeCard -/

namespace A368207Lattice

open Finset

abbrev q50 (n : ℕ) := Σ d : {d : ℕ // d ∈ n.divisors}, Fin d.val

def q56 {n : ℕ} (t : q50 n) : q74 n :=
  ⟨span ((t.1.val : ℤ),0) ((t.2.val : ℤ),(n/t.1.val : ℕ)),
    ((t.1.val : ℤ),0), ((t.2.val : ℤ),(n/t.1.val : ℕ)), rfl, by
      dsimp [det]
      rw [zero_mul,sub_zero]
      exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp t.1.property).1⟩

lemma v4 {n d : ℕ} (hn : 0 < n) (hd : d ∈ n.divisors) :
    0 < n/d := by
  have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz,mul_zero] at he
  exact hn.ne' he.symm

lemma v7 {n : ℕ} (hn : 0 < n) :
    Function.Injective (@q56 n) := by
  intro x y hxy
  have hxpos := Nat.pos_of_mem_divisors x.1.property
  have hypos := Nat.pos_of_mem_divisors y.1.property
  have hxq := v4 hn x.1.property
  have hyq := v4 hn y.1.property
  have hs := congrArg Subtype.val hxy
  change span ((x.1.val : ℤ),0) ((x.2.val : ℤ),(n/x.1.val : ℕ)) =
    span ((y.1.val : ℤ),0) ((y.2.val : ℤ),(n/y.1.val : ℕ)) at hs
  have he := q60 (by exact_mod_cast hxpos) (by exact_mod_cast hxq)
    (by positivity) (by exact_mod_cast x.2.isLt)
    (by exact_mod_cast hypos) (by exact_mod_cast hyq)
    (by positivity) (by exact_mod_cast y.2.isLt) hs
  have hd : x.1=y.1 := Subtype.ext (Int.natCast_inj.mp he.1)
  cases x with
  | mk d r =>
    cases y with
    | mk e s =>
      dsimp at hd
      subst e
      have hrs : r=s := Fin.ext (Int.natCast_inj.mp he.2.1)
      subst s
      rfl

lemma v1 {n : ℕ} (hn : 0 < n) :
    Function.Surjective (@q56 n) := by
  intro L
  obtain ⟨h,r,g,hh,hg,hr,hrh,he,hspan⟩ := q46 hn L
  let d := h.toNat
  have hd : (d : ℤ)=h := Int.toNat_of_nonneg hh.le
  have hgg : (g.toNat : ℤ)=g := Int.toNat_of_nonneg hg.le
  have hrr : (r.toNat : ℤ)=r := Int.toNat_of_nonneg hr
  have hdpos : 0 < d := by omega
  have hprod : d*g.toNat=n := by
    exact_mod_cast (show (d:ℤ)*(g.toNat:ℤ)=(n:ℤ) by rw [hd,hgg]; exact he)
  have hdm : d∈n.divisors := Nat.mem_divisors.mpr ⟨⟨g.toNat,hprod.symm⟩,hn.ne'⟩
  have hdiv : n/d=g.toNat := by rw [←hprod,Nat.mul_div_right _ hdpos]
  have hrlt : r.toNat<d := by omega
  refine ⟨⟨⟨d,hdm⟩,⟨r.toNat,hrlt⟩⟩,?_⟩
  apply Subtype.ext
  change span ((d:ℤ),0) ((r.toNat:ℤ),(n/d:ℕ))=L.val
  rw [hd,hrr,hdiv,hgg]
  exact hspan

noncomputable def q45 {n : ℕ} (hn : 0 < n) : q50 n ≃ q74 n :=
  Equiv.ofBijective q56 ⟨v7 hn,v1 hn⟩

lemma q13 {n : ℕ} (hn : 0 < n) : Finite (q74 n) :=
  Finite.of_equiv (q50 n) (q45 hn)

lemma q38 {n : ℕ} (hn : 0 < n) :
    Nat.card (q74 n) = ArithmeticFunction.sigma 1 n := by
  rw [←Nat.card_congr (q45 hn), Nat.card_eq_fintype_card]
  simp only [q50,Fintype.card_sigma,Fintype.card_fin]
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.sum_coe_sort n.divisors id

end A368207Lattice

/- A368207Minimum -/

namespace A368207Lattice

@[simp] theorem height_zero_iff (w : V) : q77 w = 0 ↔ w = (0,0) := by
  rcases w with ⟨x,y⟩
  simp [q77]

theorem q42 (g : ℤ) (w : V) :
    q77 (g*w.1,g*w.2) = g.natAbs * q77 w := by
  simp only [q77, Int.natAbs_mul]
  exact (mul_max _ _ _).symm

theorem q54 (w : V) : (q77 w : ℤ) = max |w.1| |w.2| := by
  simp [q77, Nat.cast_max]

theorem q03 {L : Set V} {w z : V} (hw : q75 L w)
    (hz : z ∈ L) (hz0 : z ≠ (0,0)) :
    max |w.1| |w.2| ≤ max |z.1| |z.2| := by
  have h := Int.ofNat_le.mpr (hw.2.2 z hz hz0)
  simpa only [q54] using h

theorem q09 {L : Set V} {u v : V}
    (hs : span u v = L) (hd : det u v ≠ 0) : ∃ w, q75 L w := by
  classical
  have hu0 : u ≠ (0,0) := by
    intro h
    apply hd
    simp [h,det]
  have hu : u ∈ L := hs ▸ q35 u v
  have he : ∃ r : ℕ, ∃ w ∈ L, w ≠ (0,0) ∧ q77 w = r :=
    ⟨q77 u,u,hu,hu0,rfl⟩
  obtain ⟨w,hw,hw0,hwr⟩ := Nat.find_spec he
  refine ⟨w,hw,hw0,?_⟩
  intro z hz hz0
  rw [hwr]
  exact Nat.find_min' he ⟨z,hz,hz0,rfl⟩

theorem y2 {L : Set V} {u v w : V}
    (hs : span u v = L) (hw : q75 L w)
    (k l : ℤ) (hkl : w = lin u v k l) : Int.gcd k l = 1 := by
  obtain ⟨k',hk⟩ := Int.gcd_dvd_left k l
  obtain ⟨l',hl⟩ := Int.gcd_dvd_right k l
  let z := lin u v k' l'
  have hz : z ∈ L := hs ▸ (show z ∈ span u v from ⟨k',l',rfl⟩)
  have hwz : w = ((Int.gcd k l:ℤ)*z.1,(Int.gcd k l:ℤ)*z.2) := by
    rw [hkl]
    apply Prod.ext
    · have h₁ := congrArg (fun t : ℤ => t*u.1) hk
      have h₂ := congrArg (fun t : ℤ => t*v.1) hl
      dsimp [lin,z]
      nlinarith only [h₁,h₂]
    · have h₁ := congrArg (fun t : ℤ => t*u.2) hk
      have h₂ := congrArg (fun t : ℤ => t*v.2) hl
      dsimp [lin,z]
      nlinarith only [h₁,h₂]
  have hz0 : z ≠ (0,0) := by
    intro h
    apply hw.2.1
    rw [hwz,h]
    simp
  have hheight : q77 w = Int.gcd k l * q77 z := by
    rw [hwz,q42]
    simp
  have hpz : 0 < q77 z := Nat.pos_of_ne_zero ((height_zero_iff z).not.mpr hz0)
  have hpw : 0 < q77 w := Nat.pos_of_ne_zero ((height_zero_iff w).not.mpr hw.2.1)
  have hm := hw.2.2 z hz hz0
  rw [hheight] at hm hpw
  have hg : 0 < Int.gcd k l := by
    by_contra hg
    have h0 : Int.gcd k l = 0 := by omega
    simp only [h0,zero_mul,lt_self_iff_false] at hpw
  nlinarith

theorem q18 {L : Set V} {u v w : V}
    (hs : span u v = L) (hw : q75 L w) :
    ∃ z, span w z = L ∧ det w z = det u v := by
  obtain ⟨k,l,hkl⟩ := (show w ∈ span u v by simpa only [hs] using hw.1)
  have hg := y2 hs hw k l hkl
  let p := -Int.gcdB k l
  let q := Int.gcdA k l
  have hd : k*q-l*p=1 := by
    have h := Int.gcd_eq_gcd_ab k l
    rw [hg] at h
    dsimp [p,q]
    norm_num at h
    nlinarith only [h]
  refine ⟨lin u v p q,?_,?_⟩
  · rw [hkl,q52 u v k l p q hd,hs]
  · rw [hkl,q71,hd,one_mul]

end A368207Lattice

/- A368207Symmetry -/

namespace A368207Lattice

def negV (w : V) : V := (-w.1,-w.2)
def q78 (w : V) : V := (w.2,w.1)

@[simp] theorem negV_negV (w : V) : negV (negV w) = w := by
  rcases w with ⟨x,y⟩; simp [negV]
@[simp] theorem reflect_reflect (w : V) : q70 (q70 w) = w := by
  rcases w with ⟨x,y⟩; simp [q70]
@[simp] theorem swapV_swapV (w : V) : q78 (q78 w) = w := by
  rcases w with ⟨x,y⟩; rfl

@[simp] theorem height_negV (w : V) : q77 (negV w) = q77 w := by simp [q77,negV]
@[simp] theorem height_reflect (w : V) : q77 (q70 w) = q77 w := by simp [q77,q70]
@[simp] theorem height_swapV (w : V) : q77 (q78 w) = q77 w := by simp [q77,q78,max_comm]

theorem q59 (f : V → V)
    (hf : ∀ u v k l, f (lin u v k l) = lin (f u) (f v) k l) (u v : V) :
    f '' span u v = span (f u) (f v) := by
  ext w
  constructor
  · rintro ⟨z,⟨k,l,rfl⟩,rfl⟩
    exact ⟨k,l,hf u v k l⟩
  · rintro ⟨k,l,rfl⟩
    exact ⟨lin u v k l,⟨k,l,rfl⟩,hf u v k l⟩

theorem q63 (u v : V) : span v u = span u v := by
  ext w
  constructor <;> rintro ⟨k,l,rfl⟩ <;> refine ⟨l,k,?_⟩ <;>
    apply Prod.ext <;> simp [lin,add_comm]

theorem q17 (u v : V) : span u (negV v) = span u v := by
  ext w
  constructor <;> rintro ⟨k,l,rfl⟩ <;> refine ⟨k,-l,?_⟩ <;>
    apply Prod.ext <;> simp [lin,negV]

theorem q29 (u v : V) : span (negV u) v = span u v := by
  rw [q63,q17,q63]

theorem q32 (u v : V) : span (negV u) (negV v) = span u v := by
  rw [q29,q17]

theorem q02 (u v : V) : negV '' span u v = span u v := by
  rw [q59 negV (by intros; apply Prod.ext <;> simp [negV,lin] <;> ring),
    q32]

theorem x6 (u v : V) :
    q70 '' span u v = span (q70 u) (q70 v) :=
  q59 q70 (by intros; apply Prod.ext <;> simp [q70,lin] <;> ring) u v

theorem z5 (u v : V) :
    q78 '' span u v = span (q78 u) (q78 v) :=
  q59 q78 (by intros; rfl) u v

@[simp] theorem image_reflect_reflect (L : Set V) : q70 '' (q70 '' L) = L := by
  simp [Set.image_image]

@[simp] theorem image_swapV_swapV (L : Set V) : q78 '' (q78 '' L) = L := by
  simp [Set.image_image]

theorem q34 {L : Set V} {w : V} (hw : q75 L w)
    (f : V → V) (hf : Function.Involutive f) (h0 : f (0,0) = (0,0))
    (hh : ∀ z, q77 (f z) = q77 z) : q75 (f '' L) (f w) := by
  refine ⟨⟨w,hw.1,rfl⟩,?_,?_⟩
  · intro h
    exact hw.2.1 (hf.injective (h.trans h0.symm))
  · rintro z ⟨x,hx,rfl⟩ hx0
    have hxn : x ≠ (0,0) := by intro h; apply hx0; simpa only [h] using h0
    simpa only [hh] using hw.2.2 x hx hxn

theorem q40 {L : Set V} {u v w : V}
    (hs : span u v = L) (hw : q75 L w) : q75 L (negV w) := by
  have h := q34 hw negV negV_negV rfl height_negV
  have he : negV '' L = L := by rw [← hs,q02]
  simpa only [he] using h

theorem q01 {L : Set V} {w : V} (hw : q75 L w) :
    q75 (q70 '' L) (q70 w) :=
  q34 hw q70 reflect_reflect rfl height_reflect

theorem q23 {L : Set V} {w : V} (hw : q75 L w) :
    q75 (q78 '' L) (q78 w) :=
  q34 hw q78 swapV_swapV rfl height_swapV

theorem q27 {L : Set V} (h : q80 L) : q79 (q70 '' L) := by
  obtain ⟨a,b,c,d,hs,hspan⟩ := h
  refine ⟨a,b,c,d,hs,?_⟩
  rw [← hspan,x6]
  change span (a,-c) (d,b) = span (a,-c) (negV (d,b))
  rw [q17]

theorem q24 {L : Set V} (h : q79 L) : q80 (q70 '' L) := by
  obtain ⟨a,b,c,d,hs,hspan⟩ := h
  refine ⟨a,b,c,d,hs,?_⟩
  rw [← hspan,x6]
  simp only [q70,neg_neg]
  simpa only [negV,neg_neg] using (q17 (a,c) (-d,b)).symm

theorem q22 {a b c d : ℤ} (h : q68 a b c d) : q68 b a d c :=
  ⟨h.2.1,h.1,h.2.2.2.2.2,h.2.2.2.2.1,h.2.2.2.1,h.2.2.1⟩

theorem q48 {L : Set V} (h : q80 L) : q79 (q78 '' L) := by
  obtain ⟨a,b,c,d,hs,hspan⟩ := h
  refine ⟨b,a,d,c,q22 hs,?_⟩
  rw [← hspan,z5]
  exact q63 _ _

theorem q47 {L : Set V} (h : q79 L) : q80 (q78 '' L) := by
  obtain ⟨a,b,c,d,hs,hspan⟩ := h
  refine ⟨b,a,d,c,q22 hs,?_⟩
  rw [← hspan,z5]
  exact q63 _ _

theorem q21 {L : Set V} {u v : V} (hs : span u v = L) :
    span (q70 v) (q70 u) = q70 '' L ∧
      det (q70 v) (q70 u) = det u v := by
  constructor
  · rw [q63,← x6,hs]
  · simp only [det,q70]; ring

theorem q49 {L : Set V} {u v : V} (hs : span u v = L) :
    span (q78 v) (q78 u) = q78 '' L ∧
      det (q78 v) (q78 u) = det u v := by
  constructor
  · rw [q63,← z5,hs]
  · simp only [det,q78]; ring

end A368207Lattice

/- A368207BalancedUnique -/

-- uses note #151612

/-!
Algebraic uniqueness of a balanced basis of a rank-two integral lattice.
Context: Roland Bacher, arXiv:2210.07657, windmill-basis uniqueness.
This helper does not prove the A368207 counting identity.
-/

namespace BacherResearch

theorem balanced_basis_unique
    {a b c d A B C D α β γ δ : ℤ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbal : max c d < min a b) (hBal : max C D < min A B)
    (hAeq : A = a * α - d * β) (hCeq : C = c * α + b * β)
    (hDeq : D = d * δ - a * γ) (hBeq : B = c * γ + b * δ)
    (hdet : α * δ - β * γ = 1) :
    α = 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 1 := by
  simp only [max_lt_iff, lt_min_iff] at hbal hBal
  obtain ⟨⟨hca, hda⟩, hcb, hdb⟩ := hbal
  obtain ⟨⟨hCA, hDA⟩, hCB, hDB⟩ := hBal
  have ha : 0 < a := lt_of_le_of_lt hc hca
  have hb : 0 < b := lt_of_le_of_lt hc hcb
  have hAA : 0 < A := lt_of_le_of_lt hC hCA
  have hBB : 0 < B := lt_of_le_of_lt hC hCB
  have hn : 0 < a * b + c * d := by positivity
  have haeq : (a * b + c * d) * α = b * A + d * C := by
    rw [hAeq, hCeq]; ring
  have hdeq : (a * b + c * d) * δ = c * D + a * B := by
    rw [hDeq, hBeq]; ring
  have hα : 0 < α := by
    have : 0 < (a * b + c * d) * α := by rw [haeq]; positivity
    exact pos_of_mul_pos_right this hn.le
  have hδ : 0 < δ := by
    have : 0 < (a * b + c * d) * δ := by rw [hdeq]; positivity
    exact pos_of_mul_pos_right this hn.le
  have hcInv : c = δ * C - β * B := by
    rw [hCeq, hBeq]
    linear_combination -c * hdet
  have hdInv : d = γ * A + α * D := by
    rw [hAeq, hDeq]
    linear_combination -d * hdet
  have hprod : β * γ = 0 := by
    have hp : 0 ≤ β * γ := by have := mul_pos hα hδ; omega
    by_contra he
    have hp' : 0 < β * γ := lt_of_le_of_ne hp (Ne.symm he)
    rcases mul_pos_iff.mp hp' with ⟨hβ, hγ⟩ | ⟨hβ, hγ⟩
    · have hcb' : b ≤ C := by
        nlinarith only [hCeq, mul_nonneg hc hα.le,
          mul_nonneg hb.le (show 0 ≤ β - 1 by omega)]
      have had : A ≤ d := by
        nlinarith only [hdInv, mul_nonneg hα.le hD,
          mul_nonneg (show 0 ≤ γ - 1 by omega) hAA.le]
      omega
    · have hac : a ≤ D := by
        nlinarith only [hDeq, mul_nonneg hd hδ.le,
          mul_nonneg ha.le (show 0 ≤ -γ - 1 by omega)]
      have hbc : B ≤ c := by
        nlinarith only [hcInv, mul_nonneg hδ.le hC,
          mul_nonneg (show 0 ≤ -β - 1 by omega) hBB.le]
      omega
  have hα1 : α = 1 := by
    nlinarith only [hdet, hprod, hα, hδ,
      mul_nonneg (show 0 ≤ α - 1 by omega) (show 0 ≤ δ - 1 by omega)]
  have hδ1 : δ = 1 := by rw [hα1, one_mul, hprod, sub_zero] at hdet; exact hdet
  simp only [hα1, hδ1, mul_one] at hAeq hCeq hDeq hBeq
  rcases mul_eq_zero.mp hprod with hβ | hγ
  · have hγ0 : γ = 0 := by
      simp only [hβ, mul_zero, sub_zero, add_zero] at hAeq hCeq
      rcases lt_trichotomy γ 0 with h | h | h
      · nlinarith only [hAeq, hDeq, hDA, hd,
          mul_nonneg ha.le (show 0 ≤ -γ - 1 by omega)]
      · exact h
      · nlinarith only [hDeq, hda, hD,
          mul_nonneg ha.le (show 0 ≤ γ - 1 by omega)]
    exact ⟨hα1, hβ, hγ0, hδ1⟩
  · have hβ0 : β = 0 := by
      simp only [hγ, mul_zero, sub_zero, zero_add] at hDeq hBeq
      rcases lt_trichotomy β 0 with h | h | h
      · nlinarith only [hCeq, hcb, hC,
          mul_nonneg hb.le (show 0 ≤ -β - 1 by omega)]
      · exact h
      · nlinarith only [hCeq, hBeq, hCB, hc,
          mul_nonneg hb.le (show 0 ≤ β - 1 by omega)]
    exact ⟨hα1, hβ0, hγ, hδ1⟩

end BacherResearch

/- A368207Axes -/

namespace A368207Axes

open A368207Lattice

def q62 (L : Set V) : Prop :=
  ∃ a b d : ℤ, 0 ≤ d ∧ d < a ∧ d < b ∧
    (d = 0 ∨ a - d < b) ∧ span (a,0) (-d,b) = L

def q69 (L : Set V) : Prop :=
  ∃ a b c : ℤ, 0 ≤ c ∧ c < a ∧ c < b ∧
    (c = 0 ∨ b - c < a) ∧ span (a,c) (0,b) = L

def q55 (L : Set V) : Prop :=
  ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ span (a,0) (0,b) = L

lemma q37 {a b c d : ℤ} (h : q68 a b c d) : 0 < a ∧ 0 < b :=
  ⟨lt_of_le_of_lt h.1 h.2.2.1, lt_of_le_of_lt h.1 h.2.2.2.2.1⟩

lemma q00 {a b c d : ℤ} (h : q68 a b c d) :
    0 < det (a,c) (-d,b) := by
  obtain ⟨ha,hb⟩ := q37 h
  have hc := h.1
  have hd := h.2.1
  simp only [det]
  nlinarith only [mul_pos ha hb, mul_nonneg hc hd]

lemma q33 {a b c d : ℤ} (h : q68 a b c d) :
    0 < det (a,-c) (d,b) := by
  simpa only [det,neg_mul,mul_neg,sub_neg_eq_add] using q00 h

lemma u3 {u v U W : V} (hs : span u v = span U W)
    (huv : 0 < det u v) (hUW : 0 < det U W) :
    ∃ α β γ δ : ℤ, U = lin u v α β ∧ W = lin u v γ δ ∧ α*δ-β*γ=1 := by
  obtain ⟨α,β,hU⟩ := (show U ∈ span u v by rw [hs]; exact q35 U W)
  obtain ⟨γ,δ,hW⟩ := (show W ∈ span u v by rw [hs]; exact q16 U W)
  refine ⟨α,β,γ,δ,hU,hW,?_⟩
  have heq := z0 hs huv.le hUW.le
  apply mul_right_cancel₀ huv.ne'
  rw [one_mul,← q71,← hU,← hW,heq]

-- Uses the public balanced-basis uniqueness helper from desk note #151612.
lemma u8 {a b c d A B C D : ℤ}
    (h : q68 a b c d) (H : q68 A B C D)
    (hs : span (a,c) (-d,b) = span (A,C) (-D,B)) :
    a = A ∧ b = B ∧ c = C ∧ d = D := by
  obtain ⟨α,β,γ,δ,hU,hW,hdet⟩ := u3 hs
    (q00 h) (q00 H)
  have hAeq : A = a*α-d*β := by
    have hh := congrArg Prod.fst hU
    dsimp [lin] at hh
    nlinarith only [hh]
  have hCeq : C = c*α+b*β := by
    have hh := congrArg Prod.snd hU
    dsimp [lin] at hh
    nlinarith only [hh]
  have hDeq : D = d*δ-a*γ := by
    have hh := congrArg Prod.fst hW
    dsimp [lin] at hh
    nlinarith only [hh]
  have hBeq : B = c*γ+b*δ := by
    have hh := congrArg Prod.snd hW
    dsimp [lin] at hh
    nlinarith only [hh]
  have hbal : max c d < min a b :=
    lt_min_iff.mpr ⟨max_lt_iff.mpr ⟨h.2.2.1,h.2.2.2.1⟩,
      max_lt_iff.mpr ⟨h.2.2.2.2.1,h.2.2.2.2.2⟩⟩
  have hBal : max C D < min A B :=
    lt_min_iff.mpr ⟨max_lt_iff.mpr ⟨H.2.2.1,H.2.2.2.1⟩,
      max_lt_iff.mpr ⟨H.2.2.2.2.1,H.2.2.2.2.2⟩⟩
  obtain ⟨hα,hβ,hγ,hδ⟩ := BacherResearch.balanced_basis_unique
    h.1 h.2.1 H.1 H.2.1 hbal hBal hAeq hCeq hDeq hBeq hdet
  simp only [hα,hβ,hγ,hδ,mul_one,mul_zero,sub_zero,zero_add,add_zero] at hAeq hCeq hDeq hBeq
  exact ⟨hAeq.symm,hBeq.symm,hCeq.symm,hDeq.symm⟩

lemma w5 {a b c d A B C D α β γ δ : ℤ}
    (h : q68 a b c d) (H : q68 A B C D)
    (hAeq : A = a*α-d*β) (hCeq : -C = c*α+b*β)
    (hDeq : D = a*γ-d*δ) (hBeq : B = c*γ+b*δ)
    (hdet : α*δ-β*γ=1) : α=1 ∧ δ=1 ∧ (β=0 ∨ γ=0) := by
  obtain ⟨ha,hb⟩ := q37 h
  obtain ⟨hA,hB⟩ := q37 H
  rcases h with ⟨hc,hd,hca,hda,hcb,hdb⟩
  rcases H with ⟨hC,hD,hCA,hDA,hCB,hDB⟩
  have hn : 0 < a*b+c*d := by positivity
  have hαeq : (a*b+c*d)*α=b*A-d*C := by
    linear_combination -b*hAeq-d*hCeq
  have hδeq : (a*b+c*d)*δ=a*B-c*D := by
    linear_combination -a*hBeq+c*hDeq
  have hβeq : (a*b+c*d)*β= -c*A-a*C := by
    linear_combination c*hAeq-a*hCeq
  have hγeq : (a*b+c*d)*γ=b*D+d*B := by
    linear_combination -b*hDeq-d*hBeq
  have hα : 0 < α := by
    apply pos_of_mul_pos_right (a := a*b+c*d) _ hn.le
    rw [hαeq]
    nlinarith only [mul_pos hb (sub_pos.mpr hCA),
      mul_nonneg (sub_nonneg.mpr hdb.le) hC]
  have hδ : 0 < δ := by
    apply pos_of_mul_pos_right (a := a*b+c*d) _ hn.le
    rw [hδeq]
    nlinarith only [mul_pos ha (sub_pos.mpr hDB),
      mul_nonneg (sub_nonneg.mpr hca.le) hD]
  have hβ : β ≤ 0 := by
    apply nonpos_of_mul_nonpos_right (a := a*b+c*d) _ hn
    rw [hβeq]
    nlinarith only [mul_nonneg hc hA.le,mul_nonneg ha.le hC]
  have hγ : 0 ≤ γ := by
    apply nonneg_of_mul_nonneg_right (a := a*b+c*d) _ hn
    rw [hγeq]
    positivity
  have hβγ : β*γ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ hγ
  have hα1 : α=1 := by
    nlinarith only [hdet,hβγ,hα,mul_nonneg hα.le (show 0 ≤ δ-1 by omega)]
  have hδ1 : δ=1 := by
    nlinarith only [hdet,hβγ,hδ,mul_nonneg hδ.le (show 0 ≤ α-1 by omega)]
  have hzero : β*γ=0 := by nlinarith only [hdet,hα1,hδ1]
  exact ⟨hα1,hδ1,mul_eq_zero.mp hzero⟩

lemma z8 {L : Set V} (hb : q80 L) (hw : q79 L) :
    q62 L ∨ q69 L := by
  obtain ⟨a,b,c,d,hstd,hspan⟩ := hb
  obtain ⟨A,B,C,D,Hstd,Hspan⟩ := hw
  have hsame := hspan.trans Hspan.symm
  obtain ⟨α,β,γ,δ,hU,hW,hdet⟩ := u3 hsame
    (q00 hstd) (q33 Hstd)
  have hAeq : A = a*α-d*β := by
    have hh := congrArg Prod.fst hU
    dsimp [lin] at hh
    nlinarith only [hh]
  have hCeq : -C = c*α+b*β := by
    have hh := congrArg Prod.snd hU
    dsimp [lin] at hh
    nlinarith only [hh]
  have hDeq : D = a*γ-d*δ := by
    have hh := congrArg Prod.fst hW
    dsimp [lin] at hh
    nlinarith only [hh]
  have hBeq : B = c*γ+b*δ := by
    have hh := congrArg Prod.snd hW
    dsimp [lin] at hh
    nlinarith only [hh]
  obtain ⟨hα,hδ,hcases⟩ := w5 hstd Hstd hAeq hCeq hDeq hBeq hdet
  obtain ⟨ha,hb⟩ := q37 hstd
  rcases hstd with ⟨hc,hd,hca,hda,hcb,hdb⟩
  rcases Hstd with ⟨hC,hD,hCA,hDA,hCB,hDB⟩
  simp only [hα,hδ,mul_one] at hAeq hCeq hDeq hBeq
  rcases hcases with hβ | hγ
  · have hc0 : c=0 := by simp only [hβ,mul_zero,add_zero] at hCeq; omega
    have hB : B=b := by simpa only [hc0,zero_mul,zero_add] using hBeq
    refine Or.inl ⟨a,b,d,hd,hda,hdb,?_,?_⟩
    · by_cases hd0 : d=0
      · exact Or.inl hd0
      · right
        have hdpos : 0 < d := by omega
        have hγpos : 0 < γ := by
          apply pos_of_mul_pos_right (a := a) _ ha.le
          nlinarith only [hDeq,hD,hdpos]
        have hp := mul_nonneg ha.le (show 0 ≤ γ-1 by omega)
        nlinarith only [hDeq,hDB,hB,hp]
    · simpa only [hc0] using hspan
  · have hd0 : d=0 := by simp only [hγ,mul_zero,zero_sub] at hDeq; omega
    have hA : A=a := by simpa only [hd0,zero_mul,sub_zero] using hAeq
    refine Or.inr ⟨a,b,c,hc,hca,hcb,?_,?_⟩
    · by_cases hc0 : c=0
      · exact Or.inl hc0
      · right
        have hcpos : 0 < c := by omega
        have hβneg : β < 0 := by
          by_contra hh
          have hp := mul_nonneg hb.le (show 0 ≤ β by omega)
          nlinarith only [hCeq,hC,hcpos,hp]
        have hp := mul_nonneg hb.le (show 0 ≤ -β-1 by omega)
        nlinarith only [hCeq,hCA,hA,hp]
    · simpa only [hd0,neg_zero] using hspan

lemma x7 {L : Set V} (h : q62 L) : q80 L ∧ q79 L := by
  obtain ⟨a,b,d,hd,hda,hdb,hcond,hspan⟩ := h
  have ha : 0<a := lt_of_le_of_lt hd hda
  have hb : 0<b := lt_of_le_of_lt hd hdb
  have hblack : q80 L := ⟨a,b,0,d,⟨le_rfl,hd,ha,hda,hb,hdb⟩,hspan⟩
  refine ⟨hblack,?_⟩
  by_cases hd0 : d=0
  · refine ⟨a,b,0,0,⟨le_rfl,le_rfl,ha,ha,hb,hb⟩,?_⟩
    simpa only [hd0,neg_zero] using hspan
  · have hbound : a-d<b := hcond.resolve_left hd0
    have hstd : q68 a b 0 (a-d) := by
      refine ⟨le_rfl,by omega,ha,by omega,hb,hbound⟩
    refine ⟨a,b,0,a-d,hstd,?_⟩
    have hchange := q52 (a,0) (-d,b) 1 0 1 1 (by ring)
    have hcol : lin (a,0) (-d,b) 1 1 = (a-d,b) := by
      apply Prod.ext <;> simp [lin,sub_eq_add_neg]
    rw [lin_one_zero,hcol] at hchange
    simpa only [neg_zero] using hchange.trans hspan

lemma z9 {L : Set V} (h : q69 L) : q80 L ∧ q79 L := by
  obtain ⟨a,b,c,hc,hca,hcb,hcond,hspan⟩ := h
  have ha : 0<a := lt_of_le_of_lt hc hca
  have hb : 0<b := lt_of_le_of_lt hc hcb
  have hblack : q80 L := by
    refine ⟨a,b,c,0,⟨hc,le_rfl,hca,ha,hcb,hb⟩,?_⟩
    simpa only [neg_zero] using hspan
  refine ⟨hblack,?_⟩
  by_cases hc0 : c=0
  · refine ⟨a,b,0,0,⟨le_rfl,le_rfl,ha,ha,hb,hb⟩,?_⟩
    simpa only [hc0,neg_zero] using hspan
  · have hbound : b-c<a := hcond.resolve_left hc0
    have hstd : q68 a b (b-c) 0 := by
      refine ⟨by omega,le_rfl,hbound,ha,by omega,hb⟩
    refine ⟨a,b,b-c,0,hstd,?_⟩
    have hchange := q52 (a,c) (0,b) 1 (-1) 0 1 (by ring)
    have hcol : lin (a,c) (0,b) 1 (-1) = (a,-(b-c)) := by
      apply Prod.ext <;> simp [lin,sub_eq_add_neg]
    rw [hcol,lin_zero_one] at hchange
    exact hchange.trans hspan

theorem s7 (L : Set V) :
    (q80 L ∧ q79 L) ↔ q62 L ∨ q69 L := by
  constructor
  · rintro ⟨hb,hw⟩
    exact z8 hb hw
  · rintro (hh | hv)
    · exact x7 hh
    · exact z9 hv

lemma z6 {L : Set V} (h : q55 L) : q62 L ∧ q69 L := by
  obtain ⟨a,b,ha,hb,hspan⟩ := h
  constructor
  · refine ⟨a,b,0,le_rfl,ha,hb,Or.inl rfl,?_⟩
    simpa only [neg_zero] using hspan
  · exact ⟨a,b,0,le_rfl,ha,hb,Or.inl rfl,hspan⟩

theorem u7 (L : Set V) :
    (q62 L ∧ q69 L) ↔ q55 L := by
  constructor
  · rintro ⟨hh,hv⟩
    obtain ⟨a,b,d,hd,hda,hdb,_,hspan⟩ := hh
    obtain ⟨A,B,c,hc,hcA,hcB,_,Hspan⟩ := hv
    have ha : 0<a := lt_of_le_of_lt hd hda
    have hb : 0<b := lt_of_le_of_lt hd hdb
    have hA : 0<A := lt_of_le_of_lt hc hcA
    have hB : 0<B := lt_of_le_of_lt hc hcB
    have hstd : q68 a b 0 d := ⟨le_rfl,hd,ha,hda,hb,hdb⟩
    have Hstd : q68 A B c 0 := ⟨hc,le_rfl,hcA,hA,hcB,hB⟩
    have hs : span (a,0) (-d,b) = span (A,c) (-0,B) := by
      simpa only [neg_zero] using hspan.trans Hspan.symm
    have hd0 := (u8 hstd Hstd hs).2.2.2
    refine ⟨a,b,ha,hb,?_⟩
    simpa only [hd0,neg_zero] using hspan
  · exact z6

def q65 (w : V) : V := (-w.2,w.1)

@[simp] lemma unrotate_rotate (w : V) : q65 (q76 w) = w := by
  rcases w with ⟨x,y⟩
  simp [q65,q76]

@[simp] lemma rotate_unrotate (w : V) : q76 (q65 w) = w := by
  rcases w with ⟨x,y⟩
  simp [q65,q76]

lemma y5 (u v : V) :
    q76 '' span u v = span (q76 u) (q76 v) :=
  q59 q76 (by
    intros
    apply Prod.ext
    · rfl
    · simp only [q76,lin]; ring) u v

lemma w4 (u v : V) :
    q65 '' span u v = span (q65 u) (q65 v) :=
  q59 q65 (by
    intros
    apply Prod.ext
    · simp only [q65,lin]; ring
    · rfl) u v

@[simp] lemma image_unrotate_rotate (L : Set V) : q65 '' (q76 '' L) = L := by
  simp [Set.image_image]

@[simp] lemma image_rotate_unrotate (L : Set V) : q76 '' (q65 '' L) = L := by
  simp [Set.image_image]

lemma y9 {L : Set V} (h : q62 L) : q69 (q76 '' L) := by
  obtain ⟨a,b,d,hd,hda,hdb,hcond,hspan⟩ := h
  refine ⟨b,a,d,hd,hdb,hda,hcond,?_⟩
  rw [← hspan,y5]
  simp only [q76,neg_neg]
  exact (q63 (0,a) (b,d)).trans
    (by simpa only [negV,neg_zero] using (q29 (0,a) (b,d)).symm)

lemma y3 {L : Set V} (h : q69 L) : q62 (q65 '' L) := by
  obtain ⟨a,b,c,hc,hca,hcb,hcond,hspan⟩ := h
  refine ⟨b,a,c,hc,hcb,hca,hcond,?_⟩
  rw [← hspan,w4]
  change span (b,0) (-c,a) = span (-c,a) (negV (b,0))
  rw [q17,q63]

theorem u5 (L : Set V) : q62 L ↔ q69 (q76 '' L) := by
  constructor
  · exact y9
  · intro h
    simpa only [image_unrotate_rotate] using y3 h

lemma q61 (u v : V) : det (q76 u) (q76 v) = det u v := by
  simp only [det,q76]
  ring

lemma q39 (u v : V) : det (q65 u) (q65 v) = det u v := by
  simp only [det,q65]
  ring

def q64 {n : ℕ} : q74 n ≃ q74 n where
  toFun L := ⟨q76 '' L.val,by
    obtain ⟨u,v,hspan,hdet⟩ := L.property
    exact ⟨q76 u,q76 v,by rw [← y5,hspan],by rw [q61,hdet]⟩⟩
  invFun L := ⟨q65 '' L.val,by
    obtain ⟨u,v,hspan,hdet⟩ := L.property
    exact ⟨q65 u,q65 v,by rw [← w4,hspan],by rw [q39,hdet]⟩⟩
  left_inv L := Subtype.ext (image_unrotate_rotate L.val)
  right_inv L := Subtype.ext (image_rotate_unrotate L.val)

@[simp] theorem rotateMap_val {n : ℕ} (L : q74 n) :
    (q64 L).val = q76 '' L.val := rfl

theorem s4 {n : ℕ} (L : q74 n) :
    q62 L.val ↔ q69 (q64 L).val := u5 L.val

end A368207Axes

/- A368207LatticeReflection -/

namespace A368207Lattice

def q14 {n : ℕ} (L : q74 n) : q74 n :=
  ⟨q70 '' L.val, by
    obtain ⟨u, v, hs, hd⟩ := L.property
    obtain ⟨hsp, hdet⟩ := q21 hs
    exact ⟨q70 v, q70 u, hsp, hdet.trans hd⟩⟩

@[simp] theorem latticeReflect_val {n : ℕ} (L : q74 n) :
    (q14 L).val = q70 '' L.val := rfl

@[simp] theorem latticeReflect_latticeReflect {n : ℕ} (L : q74 n) :
    q14 (q14 L) = L := by
  apply Subtype.ext
  exact image_reflect_reflect L.val

def w2 (n : ℕ) : q74 n ≃ q74 n where
  toFun := q14
  invFun := q14
  left_inv := latticeReflect_latticeReflect
  right_inv := latticeReflect_latticeReflect

@[simp] theorem latticeReflectEquiv_apply (n : ℕ) (L : q74 n) :
    w2 n L = q14 L := rfl

theorem s3 (n : ℕ) :
    Function.Injective (@q14 n) := (w2 n).injective

@[simp] theorem black_latticeReflect_iff {n : ℕ} (L : q74 n) :
    q80 (q14 L).val ↔ q79 L.val := by
  constructor
  · intro h
    simpa only [latticeReflect_val, image_reflect_reflect] using q27 h
  · exact q24

@[simp] theorem white_latticeReflect_iff {n : ℕ} (L : q74 n) :
    q79 (q14 L).val ↔ q80 L.val := by
  constructor
  · intro h
    simpa only [latticeReflect_val, image_reflect_reflect] using q24 h
  · exact q27

end A368207Lattice

/- A368207BlackCard -/

namespace A368207Lattice

open Finset A368207Axes

def representations (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
      Finset.range (n + 1)).filter
    (fun q => q.1 * q.2.1 + q.2.2.1 * q.2.2.2 = n ∧
      max q.1 q.2.1 < min q.2.2.1 q.2.2.2))

abbrev q19 (n : ℕ) := {q // q ∈ representations n}
abbrev q31 (n : ℕ) := {L : q74 n // q80 L.val}
abbrev q28 (n : ℕ) := {L : q74 n // q79 L.val}

lemma w9 {n : ℕ} {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ representations n ↔
    (q.1 ≤ n ∧ q.2.1 ≤ n ∧ q.2.2.1 ≤ n ∧ q.2.2.2 ≤ n) ∧
    q.1*q.2.1+q.2.2.1*q.2.2.2=n ∧ max q.1 q.2.1 < min q.2.2.1 q.2.2.2 := by
  simp [representations]

lemma t2 {n : ℕ} (q : q19 n) :
    q68 (q.val.2.2.1 : ℤ) (q.val.2.2.2 : ℤ) (q.val.1 : ℤ) (q.val.2.1 : ℤ) := by
  have h := (w9.mp q.property).2.2
  have hy := max_lt_iff.mp (lt_min_iff.mp h).1
  have hz := max_lt_iff.mp (lt_min_iff.mp h).2
  refine ⟨by positivity,by positivity,?_,?_,?_,?_⟩
  · exact_mod_cast hy.1
  · exact_mod_cast hy.2
  · exact_mod_cast hz.1
  · exact_mod_cast hz.2

def u6 {n : ℕ} (q : q19 n) : q74 n :=
  ⟨span ((q.val.2.2.1 : ℤ),(q.val.1 : ℤ)) (-(q.val.2.1 : ℤ),(q.val.2.2.2 : ℤ)),
    ((q.val.2.2.1 : ℤ),(q.val.1 : ℤ)), (-(q.val.2.1 : ℤ),(q.val.2.2.2 : ℤ)),rfl,by
      have he := (w9.mp q.property).2.1
      simp only [det,mul_neg,sub_neg_eq_add]
      rw [add_comm]
      exact_mod_cast he⟩

def x0 {n : ℕ} (q : q19 n) : q31 n :=
  ⟨u6 q,q.val.2.2.1,q.val.2.2.2,q.val.1,q.val.2.1,
    t2 q,rfl⟩

lemma q8 (n : ℕ) :
    Function.Injective (@x0 n) := by
  intro x y heq
  have hs := congrArg (fun L : q31 n => L.val.val) heq
  change span ((x.val.2.2.1 : ℤ),(x.val.1 : ℤ)) (-(x.val.2.1 : ℤ),(x.val.2.2.2 : ℤ)) =
    span ((y.val.2.2.1 : ℤ),(y.val.1 : ℤ)) (-(y.val.2.1 : ℤ),(y.val.2.2.2 : ℤ)) at hs
  have h := u8 (t2 x) (t2 y) hs
  apply Subtype.ext
  apply Prod.ext
  · exact Int.natCast_inj.mp h.2.2.1
  · apply Prod.ext
    · exact Int.natCast_inj.mp h.2.2.2
    · exact Prod.ext (Int.natCast_inj.mp h.1) (Int.natCast_inj.mp h.2.1)

lemma q5 {n : ℕ} (_hn : 0 < n) :
    Function.Surjective (@x0 n) := by
  intro L
  obtain ⟨a,b,c,d,hstd,hspan⟩ := L.property
  obtain ⟨u,v,huv,hdet⟩ := L.val.property
  obtain ⟨ha,hb⟩ := q37 hstd
  have hc := hstd.1
  have hd := hstd.2.1
  have hnz : 0 ≤ det u v := by rw [hdet]; positivity
  have hprod : a*b+c*d=(n:ℤ) := by
    have he := z0 (hspan.trans huv.symm) (q00 hstd).le hnz
    rw [hdet] at he
    simpa only [det,mul_neg,sub_neg_eq_add] using he
  rcases hstd with ⟨hc0,hd0,hca,hda,hcb,hdb⟩
  have haN : (a.toNat : ℤ)=a := Int.toNat_of_nonneg ha.le
  have hbN : (b.toNat : ℤ)=b := Int.toNat_of_nonneg hb.le
  have hcN : (c.toNat : ℤ)=c := Int.toNat_of_nonneg hc
  have hdN : (d.toNat : ℤ)=d := Int.toNat_of_nonneg hd
  have hprodN : c.toNat*d.toNat+a.toNat*b.toNat=n := by
    exact_mod_cast (show (c.toNat:ℤ)*(d.toNat:ℤ)+(a.toNat:ℤ)*(b.toNat:ℤ)=(n:ℤ) by
      rw [haN,hbN,hcN,hdN,add_comm]; exact hprod)
  have ha_bound : a ≤ (n:ℤ) := by
    nlinarith only [hprod,mul_nonneg hc hd,mul_nonneg ha.le (show 0 ≤ b-1 by omega)]
  have hb_bound : b ≤ (n:ℤ) := by
    nlinarith only [hprod,mul_nonneg hc hd,mul_nonneg hb.le (show 0 ≤ a-1 by omega)]
  have hq : (c.toNat,d.toNat,a.toNat,b.toNat) ∈ representations n := by
    apply w9.mpr
    dsimp only
    refine ⟨⟨?_,?_,?_,?_⟩,hprodN,?_⟩
    · omega
    · omega
    · omega
    · omega
    · apply lt_min_iff.mpr
      constructor <;> apply max_lt_iff.mpr <;> constructor <;> omega
  refine ⟨⟨(c.toNat,d.toNat,a.toNat,b.toNat),hq⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change span ((a.toNat:ℤ),(c.toNat:ℤ)) (-(d.toNat:ℤ),(b.toNat:ℤ))=L.val.val
  rw [haN,hbN,hcN,hdN]
  exact hspan

noncomputable def s6 {n : ℕ} (hn : 0 < n) :
    q19 n ≃ q31 n :=
  Equiv.ofBijective x0
    ⟨q8 n,q5 hn⟩

lemma x3 {n : ℕ} (hn : 0 < n) :
    Nat.card (q31 n) = (representations n).card := by
  rw [←Nat.card_congr (s6 hn),Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

noncomputable def q07 (n : ℕ) : q31 n ≃ q28 n where
  toFun L := ⟨q14 L.val, (white_latticeReflect_iff L.val).mpr L.property⟩
  invFun L := ⟨q14 L.val, (black_latticeReflect_iff L.val).mpr L.property⟩
  left_inv L := by apply Subtype.ext; simp
  right_inv L := by apply Subtype.ext; simp

lemma w0 {n : ℕ} (hn : 0 < n) :
    Nat.card (q28 n) = (representations n).card := by
  rw [←Nat.card_congr (q07 n)]
  exact x3 hn

end A368207Lattice

/- A368207CountUnion -/

namespace A368207Lattice

theorem w8 {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card {x // P x} + Nat.card {x // Q x} + Nat.card {x // ¬P x ∧ ¬Q x} =
      Nat.card α + Nat.card {x // P x ∧ Q x} := by
  classical
  let := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  let s := Finset.univ.filter P
  let t := Finset.univ.filter Q
  have hi : s ∩ t = Finset.univ.filter (fun x => P x ∧ Q x) := by
    ext x
    simp [s,t]
  have hc : (s ∪ t)ᶜ = Finset.univ.filter (fun x => ¬P x ∧ ¬Q x) := by
    ext x
    simp [s,t]
  have h₁ := Finset.card_union_add_card_inter s t
  have h₂ := Finset.card_add_card_compl (s ∪ t)
  rw [hi] at h₁
  rw [hc] at h₂
  change s.card+t.card+(Finset.univ.filter (fun x => ¬P x ∧ ¬Q x)).card =
    Fintype.card α+(Finset.univ.filter (fun x => P x ∧ Q x)).card
  omega

theorem two_color_count {n : ℕ} (hn : 0 < n) :
    2*(representations n).card + Nat.card {L : q74 n // ¬q80 L.val ∧ ¬q79 L.val} =
      ArithmeticFunction.sigma 1 n + Nat.card {L : q74 n // q80 L.val ∧ q79 L.val} := by
  let := q13 hn
  have h := w8 (fun L : q74 n => q80 L.val) (fun L => q79 L.val)
  change Nat.card (q31 n)+Nat.card (q28 n)+
    Nat.card {L : q74 n // ¬q80 L.val ∧ ¬q79 L.val} =
    Nat.card (q74 n)+Nat.card {L : q74 n // q80 L.val ∧ q79 L.val} at h
  rw [x3 hn,w0 hn,q38 hn] at h
  omega

end A368207Lattice

/- A368207BoundaryCounts -/

namespace A368207Boundary

open Finset

/-- Number of horizontal-axis parameters admitting both colors. -/
def h (d e : ℕ) : ℕ := max 1 (2 * min d e - d)

/-- Number of q73-color lattices associated with a strict factor pair. -/
def j (d e : ℕ) : ℕ :=
  if d < e then
    if e < 2 * d then 2 * (e - d - 1)
    else if e = 2 * d then 2 * d - 1
    else 2 * d
  else 0

/-- The H1 correction written using both factors rather than their product. -/
def w (d e : ℕ) : ℕ :=
  if e ≤ 2 * d ∧ d < 2 * e then
    if d = e then 2 * d - 1
    else max 1 (2 * (2 * min d e - max d e))
  else 0

def horizontal (n : ℕ) : ℕ := ∑ d ∈ n.divisors, h d (n / d)

def q73 (n : ℕ) : ℕ := ∑ d ∈ n.divisors, j d (n / d)

def correction (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d => n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n),
    if d ^ 2 = n then 2 * d - 1
    else max 1 (2 * (2 * min d (n / d) - max d (n / d)))

theorem q44 (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    2 * h d e + 2 * h e d =
      2 + j d e + j e d + w d e + w e d := by
  unfold h j w
  split_ifs <;> omega

theorem q67 (f : ℕ → ℕ → ℕ) (n : ℕ) :
    (∑ d ∈ n.divisors, f d (n / d)) =
      ∑ d ∈ n.divisors, f (n / d) d := by
  exact (Nat.sum_divisorsAntidiagonal f).symm.trans
    (Nat.sum_divisorsAntidiagonal' f)

theorem z1 (n d : ℕ) (hd : d ∈ n.divisors) :
    w d (n / d) =
      if n ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * n then
        if d ^ 2 = n then 2 * d - 1
        else max 1 (2 * (2 * min d (n / d) - max d (n / d)))
      else 0 := by
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have h₁ : n / d ≤ 2 * d ↔ n ≤ 2 * d ^ 2 := by
    constructor <;> intro hh <;> nlinarith
  have h₂ : d < 2 * (n / d) ↔ d ^ 2 < 2 * n := by
    constructor <;> intro hh <;> nlinarith
  have h₃ : d = n / d ↔ d ^ 2 = n := by
    constructor
    · intro hh
      rw [← hmul, ← hh]
      simp [pow_two]
    · intro hh
      exact Nat.eq_of_mul_eq_mul_left hdpos (by nlinarith)
  simp only [w, h₁, h₂, h₃]

theorem x1 (n : ℕ) :
    (∑ d ∈ n.divisors, w d (n / d)) = correction n := by
  rw [correction, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun d hd => z1 n d hd)

/-- Scalar boundary-count identity needed after lattice inclusion-exclusion. -/
theorem boundary_identity (n : ℕ) :
    2 * horizontal n = n.divisors.card + q73 n + correction n := by
  have hs :
      (∑ d ∈ n.divisors, (2 * h d (n / d) + 2 * h (n / d) d)) =
        ∑ d ∈ n.divisors,
          (2 + j d (n / d) + j (n / d) d + w d (n / d) + w (n / d) d) := by
    apply Finset.sum_congr rfl
    intro d hd
    exact q44 d (n / d) (Nat.pos_of_mem_divisors hd)
      (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hs
  rw [← q67 h n, ← q67 j n, ← q67 w n, x1] at hs
  change 2 * horizontal n + 2 * horizontal n =
    n.divisors.card * 2 + q73 n + q73 n + correction n + correction n at hs
  omega

def x4 (a b : ℕ) : Finset ℕ :=
  (Finset.range (min a b)).filter (fun t => t = 0 ∨ a - t < min a b)

theorem t6 (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (x4 a b).card = h a b := by
  have hmpos : 0 < min a b := Nat.lt_min.mpr ⟨ha, hb⟩
  have hmle : min a b ≤ a := min_le_left a b
  have heq : x4 a b = insert 0 (Finset.Ioo (a - min a b) (min a b)) := by
    ext t
    simp only [x4, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_Ioo]
    omega
  rw [heq, Finset.card_insert_of_notMem (by simp), Nat.card_Ioo]
  unfold h
  omega

def z4 (d e : ℕ) : Finset ℕ :=
  if d < e then
    if e < 2 * d then Finset.Ioo 0 (e - d) else Finset.range d
  else ∅

theorem u9 (d e : ℕ) (hd : 0 < d) :
    j d e + (if d < e ∧ e = 2 * d then 1 else 0) =
      2 * (z4 d e).card := by
  unfold j z4
  split_ifs <;> simp only [Nat.card_Ioo, Finset.card_range, Finset.card_empty,
    Nat.sub_zero] <;> omega

theorem s8 (d e t : ℕ) :
    t ∈ z4 d e ↔
      t < d ∧ d < e ∧ (t = 0 → 2 * d ≤ e) ∧ (0 < t → t < e - d) := by
  unfold z4
  split_ifs <;> simp_all <;> omega

def q25 (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, (z4 d (n / d)).card

def z7 (n : ℕ) : ℕ :=
  (n.divisors.filter (fun d => n = 2 * d ^ 2)).card

theorem t4 (n : ℕ) :
    2 * q25 n = q73 n + z7 n := by
  have hs :
      (∑ d ∈ n.divisors,
        (j d (n / d) + if d < n / d ∧ n / d = 2 * d then 1 else 0)) =
        ∑ d ∈ n.divisors, 2 * (z4 d (n / d)).card := by
    exact Finset.sum_congr rfl (fun d hd =>
      u9 d (n / d) (Nat.pos_of_mem_divisors hd))
  have hb : (∑ d ∈ n.divisors, if d < n / d ∧ n / d = 2 * d then 1 else 0) =
      z7 n := by
    rw [z7, Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    have hp : 0 < d := Nat.pos_of_mem_divisors hd
    have hm : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have heq : d < n / d ∧ n / d = 2 * d ↔ n = 2 * d ^ 2 := by
      constructor
      · rintro ⟨_, hh⟩
        rw [hh] at hm
        nlinarith
      · intro hh
        have he : n / d = 2 * d :=
          Nat.eq_of_mul_eq_mul_left hp (by nlinarith)
        exact ⟨by omega, he⟩
    simp only [heq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hb] at hs
  exact hs.symm

end A368207Boundary

/- A368207AxisCard -/

namespace A368207AxisCard

open A368207Lattice A368207Axes A368207Boundary

abbrev q12 (n : ℕ) :=
  Σ d : {d : ℕ // d ∈ n.divisors},
    {t : ℕ // t ∈ x4 d.val (n/d.val)}

def q26 {n : ℕ} (x : q12 n) : q74 n :=
  ⟨span ((x.1.val:ℤ),0) (-(x.2.val:ℤ),(n/x.1.val:ℕ)),
    ((x.1.val:ℤ),0), (-(x.2.val:ℤ),(n/x.1.val:ℕ)), rfl, by
      simp only [det,zero_mul,sub_zero]
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors x.1.property)⟩

theorem x5 {n : ℕ} (x : q12 n) :
    q62 (q26 x).val := by
  have hm := x.2.property
  simp only [x4,Finset.mem_filter,Finset.mem_range] at hm
  refine ⟨(x.1.val:ℤ),(n/x.1.val:ℕ),(x.2.val:ℤ),by omega,by omega,by omega,?_,rfl⟩
  rcases hm.2 with h0 | h0
  · exact Or.inl (by exact_mod_cast h0)
  · exact Or.inr (by omega)

theorem u1 {n : ℕ} (x : q12 n) :
    q68 (x.1.val:ℤ) (n/x.1.val:ℕ) 0 (x.2.val:ℤ) := by
  have hm := x.2.property
  simp only [x4,Finset.mem_filter,Finset.mem_range] at hm
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem t1 {n : ℕ} : Function.Injective (@q26 n) := by
  intro x y hxy
  have hs := congrArg Subtype.val hxy
  have hh := u8 (u1 x) (u1 y) hs
  have hd : x.1=y.1 := Subtype.ext (Int.natCast_inj.mp hh.1)
  cases x with
  | mk d t =>
    cases y with
    | mk e s =>
      dsimp at hd
      subst e
      have hts : t=s := Subtype.ext (Int.natCast_inj.mp hh.2.2.2)
      subst s
      rfl

theorem q11 {n : ℕ} (L : q74 n) {u v : V}
    (hs : span u v=L.val) (hp : 0<det u v) : det u v=(n:ℤ) := by
  obtain ⟨U,W,hUW,hdet⟩ := L.property
  have hpos : 0≤det U W := by rw [hdet]; positivity
  exact (z0 (hs.trans hUW.symm) hp.le hpos).trans hdet

theorem s5 {n : ℕ} (hn : 0<n) (L : q74 n)
    (hL : q62 L.val) : ∃ x : q12 n, q26 x=L := by
  obtain ⟨a,b,d,hd,hda,hdb,hcond,hspan⟩ := hL
  have ha : 0<a := lt_of_le_of_lt hd hda
  have hb : 0<b := lt_of_le_of_lt hd hdb
  have hdet : det (a,0) (-d,b)=(n:ℤ) :=
    q11 L hspan (by simpa [det] using mul_pos ha hb)
  have hab : a*b=(n:ℤ) := by simpa [det] using hdet
  let A := a.toNat
  let B := b.toNat
  let D := d.toNat
  have hA : (A:ℤ)=a := Int.toNat_of_nonneg ha.le
  have hB : (B:ℤ)=b := Int.toNat_of_nonneg hb.le
  have hD : (D:ℤ)=d := Int.toNat_of_nonneg hd
  have hAp : 0<A := by omega
  have hprod : A*B=n := by
    exact_mod_cast (show (A:ℤ)*(B:ℤ)=(n:ℤ) by rw [hA,hB]; exact hab)
  have hAm : A∈n.divisors := Nat.mem_divisors.mpr ⟨⟨B,hprod.symm⟩,hn.ne'⟩
  have hdiv : n/A=B := by rw [← hprod,Nat.mul_div_right _ hAp]
  have hres : D∈x4 A (n/A) := by
    rw [hdiv]
    simp only [x4,Finset.mem_filter,Finset.mem_range]
    omega
  refine ⟨⟨⟨A,hAm⟩,⟨D,hres⟩⟩,?_⟩
  apply Subtype.ext
  change span ((A:ℤ),0) (-(D:ℤ),(n/A:ℕ))=L.val
  rw [hdiv,hA,hB,hD]
  exact hspan

def q43 {n : ℕ} (x : q12 n) :
    {L : q74 n // q62 L.val} := ⟨q26 x,x5 x⟩

noncomputable def q08 {n : ℕ} (hn : 0<n) :
    q12 n ≃ {L : q74 n // q62 L.val} :=
  Equiv.ofBijective q43 ⟨by
    intro x y h
    exact t1 (congrArg Subtype.val h),by
    intro L
    obtain ⟨x,hx⟩ := s5 hn L.val L.property
    exact ⟨x,Subtype.ext hx⟩⟩

theorem q05 {n : ℕ} (hn : 0<n) :
    Nat.card {L : q74 n // q62 L.val}=horizontal n := by
  classical
  rw [←Nat.card_congr (q08 hn),Nat.card_eq_fintype_card]
  simp only [q12,Fintype.card_sigma,Fintype.card_coe]
  calc
    _ = ∑ d ∈ n.divisors, (x4 d (n/d)).card :=
      Finset.sum_coe_sort n.divisors (fun d => (x4 d (n/d)).card)
    _ = horizontal n := by
      unfold horizontal
      apply Finset.sum_congr rfl
      intro d hd
      exact t6 d (n/d) (Nat.pos_of_mem_divisors hd)
        (v4 hn hd)

def q36 {n : ℕ} (d : {d : ℕ // d∈n.divisors}) : q74 n :=
  ⟨span ((d.val:ℤ),0) (0,(n/d.val:ℕ)),
    ((d.val:ℤ),0), (0,(n/d.val:ℕ)), rfl, by
      simp only [det,zero_mul,sub_zero]
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.property)⟩

theorem z3 {n : ℕ} (hn : 0<n) (d : {d : ℕ // d∈n.divisors}) :
    q55 (q36 d).val := by
  refine ⟨(d.val:ℤ),(n/d.val:ℕ),?_,?_,rfl⟩
  · exact_mod_cast Nat.pos_of_mem_divisors d.property
  · exact_mod_cast v4 hn d.property

theorem t8 {n : ℕ} (hn : 0<n) :
    Function.Injective (@q36 n) := by
  intro d e hde
  have hdp : (0:ℤ)<d.val := by exact_mod_cast Nat.pos_of_mem_divisors d.property
  have hep : (0:ℤ)<e.val := by exact_mod_cast Nat.pos_of_mem_divisors e.property
  have hdq : (0:ℤ)<(n/d.val:ℕ) := by exact_mod_cast v4 hn d.property
  have heq : (0:ℤ)<(n/e.val:ℕ) := by exact_mod_cast v4 hn e.property
  have hs := congrArg Subtype.val hde
  have hh := q60 hdp hdq (by omega) hdp hep heq (by omega) hep hs
  exact Subtype.ext (Int.natCast_inj.mp hh.1)

theorem t0 {n : ℕ} (hn : 0<n) (L : q74 n)
    (hL : q55 L.val) : ∃ d, q36 d=L := by
  obtain ⟨a,b,ha,hb,hspan⟩ := hL
  have hdet : det (a,0) (0,b)=(n:ℤ) :=
    q11 L hspan (by simpa [det] using mul_pos ha hb)
  have hab : a*b=(n:ℤ) := by simpa [det] using hdet
  let A := a.toNat
  let B := b.toNat
  have hA : (A:ℤ)=a := Int.toNat_of_nonneg ha.le
  have hB : (B:ℤ)=b := Int.toNat_of_nonneg hb.le
  have hAp : 0<A := by omega
  have hprod : A*B=n := by
    exact_mod_cast (show (A:ℤ)*(B:ℤ)=(n:ℤ) by rw [hA,hB]; exact hab)
  have hAm : A∈n.divisors := Nat.mem_divisors.mpr ⟨⟨B,hprod.symm⟩,hn.ne'⟩
  have hdiv : n/A=B := by rw [←hprod,Nat.mul_div_right _ hAp]
  refine ⟨⟨A,hAm⟩,?_⟩
  apply Subtype.ext
  change span ((A:ℤ),0) (0,(n/A:ℕ))=L.val
  rw [hdiv,hA,hB]
  exact hspan

noncomputable def q15 {n : ℕ} (hn : 0<n) :
    {d : ℕ // d∈n.divisors} ≃ {L : q74 n // q55 L.val} :=
  Equiv.ofBijective (fun d => ⟨q36 d,z3 hn d⟩) ⟨by
    intro d e h
    exact t8 hn (congrArg Subtype.val h),by
    intro L
    obtain ⟨d,hd⟩ := t0 hn L.val L.property
    exact ⟨d,Subtype.ext hd⟩⟩

theorem q10 {n : ℕ} (hn : 0<n) :
    Nat.card {L : q74 n // q55 L.val}=n.divisors.card := by
  rw [←Nat.card_congr (q15 hn),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem r9 {α : Type*} [Finite α] (p q : α → Prop) :
    Nat.card {x // p x ∨ q x}+Nat.card {x // p x ∧ q x} =
      Nat.card {x // p x}+Nat.card {x // q x} := by
  classical
  let : Fintype α := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hu : Finset.univ.filter (fun x => p x ∨ q x) =
      Finset.univ.filter p ∪ Finset.univ.filter q := by ext x; simp
  have hi : Finset.univ.filter (fun x => p x ∧ q x) =
      Finset.univ.filter p ∩ Finset.univ.filter q := by ext x; simp
  rw [hu,hi]
  exact Finset.card_union_add_card_inter _ _

noncomputable def t5 {n : ℕ} :
    {L : q74 n // q62 L.val} ≃ {L : q74 n // q69 L.val} :=
  Equiv.subtypeEquiv q64 (fun L => s4 L)

theorem q30 {n : ℕ} (hn : 0<n) :
    Nat.card {L : q74 n // q69 L.val}=horizontal n := by
  rw [← Nat.card_congr (@t5 n),q05 hn]

theorem colored_intersection_card {n : ℕ} (hn : 0<n) :
    Nat.card {L : q74 n // q80 L.val ∧ q79 L.val}+n.divisors.card =
      2*horizontal n := by
  let : Finite (q74 n) := q13 hn
  have hc := r9
    (fun L : q74 n => q62 L.val) (fun L => q69 L.val)
  have hu : Nat.card {L : q74 n // q62 L.val ∨ q69 L.val} =
      Nat.card {L : q74 n // q80 L.val ∧ q79 L.val} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun L => (s7 L.val).symm))
  have hi : Nat.card {L : q74 n // q62 L.val ∧ q69 L.val} =
      Nat.card {L : q74 n // q55 L.val} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun L => u7 L.val))
  rw [hu,hi,q10 hn,q05 hn,q30 hn] at hc
  omega

end A368207AxisCard

/- A368207Classification -/

namespace A368207Lattice

theorem r3 {L : Set V} {u v : V} {a c : ℤ}
    (hs : span u v = L) (hn : 0 < det u v)
    (hm : q75 L (a,c)) (hc : 0 ≤ c) (hca : c < a) :
    ∃ b d : ℤ, q68 a b c d ∧ span (a,c) (-d,b) = L ∧
      det (a,c) (-d,b) = det u v := by
  have ha : 0 < a := lt_of_le_of_lt hc hca
  obtain ⟨z,hzs,hzd⟩ := q18 hs hm
  let k := (-z.1) / a
  let d := (-z.1) % a
  let b := k*c+z.2
  have hd : 0 ≤ d := Int.emod_nonneg _ (ne_of_gt ha)
  have hda : d < a := Int.emod_lt_of_pos _ ha
  have hcol : lin (a,c) z k 1 = (-d,b) := by
    have hdiv := Int.ediv_mul_add_emod (-z.1) a
    apply Prod.ext
    · dsimp [lin,k,d]
      nlinarith only [hdiv]
    · simp [lin,b]
  have hspan : span (a,c) (-d,b) = L := by
    have hh := q52 (a,c) z 1 0 k 1 (by ring)
    rw [lin_one_zero,hcol] at hh
    exact hh.trans hzs
  have hdet : det (a,c) (-d,b) = det u v := by
    have hh := q71 (a,c) z 1 0 k 1
    rw [lin_one_zero,hcol] at hh
    simpa only [one_mul,zero_mul,sub_zero,hzd] using hh
  have hz0 : (-d,b) ≠ ((0,0):V) := by
    intro h
    have hh := hn
    rw [← hdet,h] at hh
    simp [det] at hh
  have hnorm := q03 hm (hspan ▸ q16 (a,c) (-d,b)) hz0
  have hab : a ≤ |b| := by
    simp only [abs_of_nonneg ha.le,abs_of_nonneg hc,abs_neg,abs_of_nonneg hd,
      max_eq_left hca.le] at hnorm
    exact (le_max_iff.mp hnorm).resolve_left (not_le.mpr hda)
  have hba : a ≤ b := by
    by_cases hb : 0 ≤ b
    · simpa only [abs_of_nonneg hb] using hab
    · have hb' : b ≤ -a := by rw [abs_of_nonpos (le_of_not_ge hb)] at hab; omega
      have hprod₁ := mul_le_mul_of_nonneg_left hda.le hc
      have hprod₂ := mul_lt_mul_of_pos_right hca ha
      have hprod₃ := mul_le_mul_of_nonneg_left hb' ha.le
      have hpos : 0 < a*b+c*d := by
        have hh : 0 < det (a,c) (-d,b) := by rw [hdet]; exact hn
        simpa [det] using hh
      nlinarith only [hprod₁,hprod₂,hprod₃,hpos]
  exact ⟨b,d,⟨hc,hd,hca,hda,lt_of_lt_of_le hca hba,lt_of_lt_of_le hda hba⟩,
    hspan,hdet⟩

theorem s9 {L : Set V} {u v : V} {a c : ℤ}
    (hs : span u v = L) (hn : 0 < det u v)
    (hm : q75 L (a,c)) (hac : |c| < a) : q80 L ∨ q79 L := by
  by_cases hc : 0 ≤ c
  · obtain ⟨b,d,hstd,hsp,_⟩ := r3 hs hn hm hc
      (by simpa only [abs_of_nonneg hc] using hac)
    exact Or.inl ⟨a,b,c,d,hstd,hsp⟩
  · have hm' : q75 (q70 '' L) (a,-c) := q01 hm
    have hbs := q21 hs
    have hpos : 0 < det (q70 v) (q70 u) := by rw [hbs.2]; exact hn
    obtain ⟨b,d,hstd,hsp,_⟩ := r3 hbs.1 hpos hm'
      (by omega) (by simpa only [abs_of_neg (lt_of_not_ge hc)] using hac)
    have hb : q80 (q70 '' L) := ⟨a,b,-c,d,hstd,hsp⟩
    exact Or.inr (by simpa only [image_reflect_reflect] using q27 hb)

theorem q7 {L : Set V} {u v w : V}
    (hs : span u v = L) (hn : 0 < det u v) (hm : q75 L w)
    (hh : w.2.natAbs < w.1.natAbs) : q80 L ∨ q79 L := by
  rcases w with ⟨a,c⟩
  have habs : |c| < |a| := by
    have h := Int.ofNat_lt.mpr hh
    simpa only [Int.natCast_natAbs] using h
  by_cases ha : 0 ≤ a
  · exact s9 hs hn hm
      (by simpa only [abs_of_nonneg ha] using habs)
  · have hm' : q75 L (-a,-c) := q40 hs hm
    exact s9 hs hn hm'
      (by simpa only [abs_neg,abs_of_neg (lt_of_not_ge ha)] using habs)

theorem q3 {L : Set V} {u v w : V}
    (hs : span u v = L) (hn : 0 < det u v) (hm : q75 L w)
    (hd : ¬ q66 w) : q80 L ∨ q79 L := by
  by_cases hh : w.2.natAbs < w.1.natAbs
  · exact q7 hs hn hm hh
  · have hv : w.1.natAbs < w.2.natAbs := by unfold q66 at hd; omega
    have hbs := q49 hs
    have hpos : 0 < det (q78 v) (q78 u) := by rw [hbs.2]; exact hn
    have hc := q7 hbs.1 hpos (q23 hm)
      (show (q78 w).2.natAbs < (q78 w).1.natAbs from hv)
    rcases hc with hb | hw
    · exact Or.inr (by simpa only [image_swapV_swapV] using q48 hb)
    · exact Or.inl (by simpa only [image_swapV_swapV] using q47 hw)

end A368207Lattice

/- A368207StandardMinimum -/

namespace A368207Lattice

theorem q4 {a b c d k l : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : -a < k*a-l*d ∧ k*a-l*d < a)
    (hy : -b < k*c+l*b ∧ k*c+l*b < b) : k=0 ∧ l=0 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hka := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) ha.le
    rcases lt_trichotomy l 0 with hl | rfl | hl
    · have hlb := mul_le_mul_of_nonneg_right (show l ≤ -1 by omega) hb.le
      have hkc := mul_nonpos_of_nonpos_of_nonneg hk.le hc
      nlinarith only [hy.1,hlb,hkc]
    · simp only [zero_mul,sub_zero] at hx
      nlinarith only [hx.1,hka]
    · have hld := mul_nonneg hl.le hd
      nlinarith only [hx.1,hka,hld]
  · rcases lt_trichotomy l 0 with hl | rfl | hl
    · have hlb := mul_le_mul_of_nonneg_right (show l ≤ -1 by omega) hb.le
      simp only [zero_mul,zero_add] at hy
      nlinarith only [hy.1,hlb]
    · exact ⟨rfl,rfl⟩
    · have hlb := mul_le_mul_of_nonneg_right (show 1 ≤ l by omega) hb.le
      simp only [zero_mul,zero_add] at hy
      nlinarith only [hy.2,hlb]
  · have hka := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) ha.le
    rcases lt_trichotomy l 0 with hl | rfl | hl
    · have hld := mul_nonpos_of_nonpos_of_nonneg hl.le hd
      nlinarith only [hx.2,hka,hld]
    · simp only [zero_mul,sub_zero] at hx
      nlinarith only [hx.2,hka]
    · have hlb := mul_le_mul_of_nonneg_right (show 1 ≤ l by omega) hb.le
      have hkc := mul_nonneg hk.le hc
      nlinarith only [hy.2,hlb,hkc]

theorem w1 {a b c d : ℤ} (h : q68 a b c d)
    {w : V} (hw : w ∈ span (a,c) (-d,b)) (hw0 : w ≠ (0,0)) :
    min a b ≤ max |w.1| |w.2| := by
  by_contra hh
  have hs : max |w.1| |w.2| < min a b := lt_of_not_ge hh
  have hxa : |w.1| < a := lt_of_le_of_lt (le_max_left _ _) (hs.trans_le (min_le_left _ _))
  have hyb : |w.2| < b := lt_of_le_of_lt (le_max_right _ _) (hs.trans_le (min_le_right _ _))
  obtain ⟨k,l,rfl⟩ := hw
  have hc := h.1
  have hd := h.2.1
  have ha : 0<a := lt_of_le_of_lt hc h.2.2.1
  have hb : 0<b := lt_of_le_of_lt hc h.2.2.2.2.1
  have hzero := q4 (k:=k) (l:=l) ha hb hc hd
    (by simpa only [lin,mul_neg,sub_eq_add_neg] using abs_lt.mp hxa)
    (by simpa only [lin] using abs_lt.mp hyb)
  apply hw0
  simp [lin,hzero.1,hzero.2]

theorem r0 {L : Set V} (h : q80 L) :
    ∃ w, q75 L w ∧ ¬ q66 w := by
  obtain ⟨a,b,c,d,hs,hspan⟩ := h
  have hc := hs.1
  have hd := hs.2.1
  have hca := hs.2.2.1
  have hdb := hs.2.2.2.2.2
  have ha : 0<a := lt_of_le_of_lt hc hca
  have hb : 0<b := lt_of_le_of_lt hd hdb
  by_cases hab : a≤b
  · have hu0 : (a,c) ≠ ((0,0):V) := by
      intro he; have := congrArg Prod.fst he; simp only at this; omega
    refine ⟨(a,c),⟨hspan ▸ q35 _ _,hu0,?_⟩,?_⟩
    · intro z hz hz0
      have hn := w1 hs (hspan.symm ▸ hz) hz0
      apply Int.ofNat_le.mp
      rw [q54,q54]
      simpa only [abs_of_nonneg ha.le,abs_of_nonneg hc,max_eq_left hca.le,min_eq_left hab] using hn
    · change a.natAbs ≠ c.natAbs
      intro he
      have := (Int.natAbs_inj_of_nonneg_of_nonneg ha.le hc).mp he
      omega
  · have hba : b≤a := by omega
    have hv0 : (-d,b) ≠ ((0,0):V) := by
      intro he; have := congrArg Prod.snd he; simp only at this; omega
    refine ⟨(-d,b),⟨hspan ▸ q16 _ _,hv0,?_⟩,?_⟩
    · intro z hz hz0
      have hn := w1 hs (hspan.symm ▸ hz) hz0
      apply Int.ofNat_le.mp
      rw [q54,q54]
      simpa only [abs_neg,abs_of_nonneg hb.le,abs_of_nonneg hd,max_eq_right hdb.le,min_eq_right hba] using hn
    · change (-d).natAbs ≠ b.natAbs
      rw [Int.natAbs_neg]
      intro he
      have := (Int.natAbs_inj_of_nonneg_of_nonneg hd hb.le).mp he
      omega

theorem q9 {L : Set V} (h : q79 L) :
    ∃ w, q75 L w ∧ ¬ q66 w := by
  obtain ⟨w,hm,hd⟩ := r0 (q24 h)
  refine ⟨q70 w,?_,?_⟩
  · simpa only [image_reflect_reflect] using q01 hm
  · simpa only [q66,q70,Int.natAbs_neg] using hd

theorem q2 {L : Set V} {u v : V}
    (hs : span u v = L) (hn : 0 < det u v) :
    (¬ q80 L ∧ ¬ q79 L) ↔ ∀ w, q75 L w → q66 w := by
  constructor
  · intro h w hw
    by_contra hd
    exact (q3 hs hn hw hd).elim h.1 h.2
  · intro h
    constructor
    · intro hb
      obtain ⟨w,hw,hd⟩ := r0 hb
      exact hd (h w hw)
    · intro hw
      obtain ⟨w,hm,hd⟩ := q9 hw
      exact hd (h w hm)

end A368207Lattice

/- A368207DiagonalSquare -/

namespace A368207Lattice

theorem v9
    (d e t k l : ℤ) (hd : 0 < d) (hde : d < e)
    (ht0 : 0 ≤ t) (htd : t < d)
    (hzero : t = 0 → 2 * d ≤ e) (hpos : 0 < t → t < e - d)
    (hxlo : -d ≤ k * d - l * t) (hxhi : k * d - l * t ≤ d)
    (hylo : -d ≤ k * d + l * (e - t)) (hyhi : k * d + l * (e - t) ≤ d) :
    (k = 0 ∧ l = 0) ∨ (k = 1 ∧ l = 0) ∨ (k = -1 ∧ l = 0) ∨
      (t = 0 ∧ e = 2 * d ∧ ((k = -1 ∧ l = 1) ∨ (k = 1 ∧ l = -1))) := by
  have he : 0 < e := lt_trans hd hde
  have hl : -1 ≤ l ∧ l ≤ 1 := by
    constructor
    · by_contra hh
      have hp := mul_nonneg (show 0 ≤ -l - 2 by omega) he.le
      nlinarith
    · by_contra hh
      have hp := mul_nonneg (show 0 ≤ l - 2 by omega) he.le
      nlinarith
  obtain ⟨hl₁, hl₂⟩ := hl
  interval_cases l
  · have hk : 0 ≤ k ∧ k ≤ 1 := by
      constructor
      · by_contra hh
        have hp := mul_nonneg (show 0 ≤ -k - 1 by omega) hd.le
        nlinarith
      · by_contra hh
        have hp := mul_nonneg (show 0 ≤ k - 2 by omega) hd.le
        nlinarith
    obtain ⟨hk₁, hk₂⟩ := hk
    interval_cases k
    · have ht : 0 < t := by nlinarith
      have hp := hpos ht
      nlinarith
    · have ht : t = 0 := by nlinarith
      have heq : e = 2 * d := by have hz := hzero ht; nlinarith
      exact Or.inr (Or.inr (Or.inr ⟨ht, heq, Or.inr ⟨rfl, rfl⟩⟩))
  · have hk : -1 ≤ k ∧ k ≤ 1 := by
      constructor
      · by_contra hh
        have hp := mul_nonneg (show 0 ≤ -k - 2 by omega) hd.le
        nlinarith
      · by_contra hh
        have hp := mul_nonneg (show 0 ≤ k - 2 by omega) hd.le
        nlinarith
    obtain ⟨hk₁, hk₂⟩ := hk
    interval_cases k
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · have hk : -1 ≤ k ∧ k ≤ 0 := by
      constructor
      · by_contra hh
        have hp := mul_nonneg (show 0 ≤ -k - 2 by omega) hd.le
        nlinarith
      · by_contra hh
        have hp := mul_nonneg (show 0 ≤ k - 1 by omega) hd.le
        nlinarith
    obtain ⟨hk₁, hk₂⟩ := hk
    interval_cases k
    · have ht : t = 0 := by nlinarith
      have heq : e = 2 * d := by have hz := hzero ht; nlinarith
      exact Or.inr (Or.inr (Or.inr ⟨ht, heq, Or.inl ⟨rfl, rfl⟩⟩))
    · have ht : 0 < t := by nlinarith
      have hp := hpos ht
      nlinarith

theorem v6 (v : V) (d : ℤ) (hd : 0 ≤ d) :
    q77 v ≤ d.natAbs ↔
      -d ≤ v.1 ∧ v.1 ≤ d ∧ -d ≤ v.2 ∧ v.2 ≤ d := by
  simp only [q77, max_le_iff]
  have h₁ : v.1.natAbs ≤ d.natAbs ↔ -d ≤ v.1 ∧ v.1 ≤ d := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs,
      abs_of_nonneg hd, abs_le]
  have h₂ : v.2.natAbs ≤ d.natAbs ↔ -d ≤ v.2 ∧ v.2 ≤ d := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs,
      abs_of_nonneg hd, abs_le]
  rw [h₁, h₂]
  tauto

theorem t3
    (d e t : ℤ) (hd : 0 < d) (hde : d < e)
    (ht0 : 0 ≤ t) (htd : t < d)
    (hzero : t = 0 → 2 * d ≤ e) (hpos : 0 < t → t < e - d)
    (v : V) (hv : v ∈ span (d, d) (-t, e - t)) (hb : q77 v ≤ d.natAbs) :
    v = (0, 0) ∨ v = (d, d) ∨ v = (-d, -d) ∨
      (t = 0 ∧ e = 2 * d ∧ (v = (d, -d) ∨ v = (-d, d))) := by
  obtain ⟨k, l, rfl⟩ := hv
  obtain ⟨hxlo, hxhi, hylo, hyhi⟩ := (v6 _ d hd.le).mp hb
  simp only [lin] at hxlo hxhi hylo hyhi
  have hxy : k * d + l * -t = k * d - l * t := by ring
  rw [hxy] at hxlo hxhi
  rcases v9 d e t k l hd hde ht0 htd hzero hpos hxlo hxhi hylo hyhi
    with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hc⟩
  · simp [lin]
  · simp [lin]
  · simp [lin]
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr ?_⟩))
      apply Prod.ext <;> dsimp [lin] <;> ring
    · refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl ?_⟩))
      apply Prod.ext <;> dsimp [lin] <;> ring

theorem r1
    {L : Set V} {d : ℤ} (hm : q75 L (d, d))
    {v : V} (hv : v ∈ L) (hne : v ≠ (0, 0)) (hle : q77 v ≤ d.natAbs) :
    q75 L v := by
  refine ⟨hv, hne, ?_⟩
  intro z hz hzne
  exact hle.trans (by simpa [q77] using hm.2.2 z hz hzne)

theorem s0 (d e t : ℤ)
    (hd : 0 < d) (he : 0 < e) (ht0 : 0 ≤ t) (htd : t < d) :
    (q75 (span (d, d) (-t, e - t)) (d, d) ∧
      ∀ v, q75 (span (d, d) (-t, e - t)) v → q66 v) ↔
      (d < e ∧ (t = 0 → 2 * d ≤ e) ∧ (0 < t → t < e - d)) := by
  constructor
  · rintro ⟨hm, hall⟩
    have full_coords (v : V) (hv : v ∈ span (d, d) (-t, e - t))
        (hne : v ≠ (0, 0)) (hle : q77 v ≤ d.natAbs) :
        d.natAbs ≤ v.1.natAbs ∧ d.natAbs ≤ v.2.natAbs := by
      have hvmin := r1 hm hv hne hle
      have heq := hall v hvmin
      change v.1.natAbs = v.2.natAbs at heq
      have hb : d.natAbs ≤ q77 v := by simpa [q77] using hm.2.2 v hv hne
      simp only [q77, heq, max_self] at hb
      exact ⟨by simpa [heq] using hb, hb⟩
    have hvne : (-t, e - t) ≠ (0, 0) := by
      intro hz
      have hx := congrArg Prod.fst hz
      have hy := congrArg Prod.snd hz
      dsimp at hx hy
      omega
    have htAbs : t.natAbs < d.natAbs :=
      Int.natAbs_lt_natAbs_of_nonneg_of_lt ht0 htd
    have hde : d < e := by
      by_contra hh
      have hb : q77 (-t, e - t) ≤ d.natAbs :=
        (v6 _ d hd.le).mpr (by dsimp; omega)
      have hf := (full_coords (-t, e - t) (q16 _ _) hvne hb).1
      simp only [Int.natAbs_neg] at hf
      omega
    refine ⟨hde, ?_, ?_⟩
    · intro hz
      by_contra hh
      let v : V := (-d, e - d)
      have hv : v ∈ span (d, d) (-t, e - t) := by
        refine ⟨-1, 1, ?_⟩
        apply Prod.ext <;> dsimp [v, lin] <;> rw [hz] <;> ring
      have hne : v ≠ (0, 0) := by
        intro hv0
        have hx := congrArg Prod.fst hv0
        dsimp [v] at hx
        omega
      have hb : q77 v ≤ d.natAbs :=
        (v6 _ d hd.le).mpr (by dsimp [v]; omega)
      have hf := (full_coords v hv hne hb).2
      have hlt : (e - d).natAbs < d.natAbs :=
        Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
      dsimp [v] at hf
      omega
    · intro htpos
      by_contra hh
      have hb : q77 (-t, e - t) ≤ d.natAbs :=
        (v6 _ d hd.le).mpr (by dsimp; omega)
      have hf := (full_coords (-t, e - t) (q16 _ _) hvne hb).1
      simp only [Int.natAbs_neg] at hf
      omega
  · rintro ⟨hde, hz, hp⟩
    have hdne : (d, d) ≠ (0, 0) := by
      intro hh
      have hx := congrArg Prod.fst hh
      dsimp at hx
      omega
    have hm : q75 (span (d, d) (-t, e - t)) (d, d) := by
      refine ⟨q35 _ _, hdne, ?_⟩
      intro v hv hne
      change max d.natAbs d.natAbs ≤ q77 v
      rw [max_self]
      by_cases hb : d.natAbs ≤ q77 v
      · exact hb
      have hsq := t3 d e t hd hde ht0 htd hz hp v hv
        (by omega : q77 v ≤ d.natAbs)
      rcases hsq with hv0 | rfl | rfl | ⟨_, _, rfl | rfl⟩
      · exact (hne hv0).elim
      all_goals simp [q77]
    refine ⟨hm, ?_⟩
    intro v hv
    have hb : q77 v ≤ d.natAbs := by
      simpa [q77] using hv.2.2 (d, d) (q35 _ _) hdne
    rcases t3 d e t hd hde ht0 htd hz hp v hv.1 hb
      with rfl | rfl | rfl | ⟨_, _, rfl | rfl⟩ <;> simp [q66]

theorem r2 (d e t : ℤ)
    (hd : 0 < d) (he : 0 < e) (ht0 : 0 ≤ t) (htd : t < d)
    (hc : d < e ∧ (t = 0 → 2 * d ≤ e) ∧ (0 < t → t < e - d)) :
    q75 (span (d, d) (-t, e - t)) (-d, d) ↔ t = 0 ∧ e = 2 * d := by
  have hm := ((s0 d e t hd he ht0 htd).mpr hc).1
  constructor
  · intro hv
    have hs := t3 d e t hd hc.1 ht0 htd hc.2.1 hc.2.2
      (-d, d) hv.1 (by simp [q77])
    rcases hs with h | h | h | h
    · have hh := congrArg Prod.snd h
      dsimp at hh
      omega
    · have hh := congrArg Prod.fst h
      dsimp at hh
      omega
    · have hh := congrArg Prod.snd h
      dsimp at hh
      omega
    · exact ⟨h.1, h.2.1⟩
  · rintro ⟨rfl, rfl⟩
    apply r1 hm
    · refine ⟨-1, 1, ?_⟩
      apply Prod.ext <;> dsimp [lin] <;> ring
    · intro hh
      have hx := congrArg Prod.snd hh
      dsimp at hx
      omega
    · simp [q77]

theorem y6 (d e t x : ℤ) (he : 0 < e) :
    (x, x) ∈ span (d, d) (-t, e - t) ↔ d ∣ x := by
  constructor
  · rintro ⟨k, l, hxy⟩
    have hx := congrArg Prod.fst hxy
    have hy := congrArg Prod.snd hxy
    dsimp [lin] at hx hy
    have hl : l * e = 0 := by nlinarith
    have hl0 : l = 0 := (mul_eq_zero.mp hl).resolve_right (ne_of_gt he)
    refine ⟨k, ?_⟩
    rw [hl0] at hx
    nlinarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, 0, ?_⟩
    apply Prod.ext <;> dsimp [lin] <;> ring

theorem v8 (d e t : ℤ) (v : V)
    (hv : v ∈ span (d, d) (-t, e - t)) : e ∣ v.2 - v.1 := by
  obtain ⟨k, l, rfl⟩ := hv
  refine ⟨l, ?_⟩
  dsimp [lin]
  ring

/-- Normalized diagonal-basis parameters uniquely determine their span. -/
theorem w7 (d e t D E T : ℤ)
    (hd : 0 < d) (he : 0 < e) (hD : 0 < D) (hE : 0 < E)
    (ht0 : 0 ≤ t) (htd : t < d) (hT0 : 0 ≤ T) (hTD : T < D)
    (hs : span (d, d) (-t, e - t) = span (D, D) (-T, E - T)) :
    d = D ∧ e = E ∧ t = T := by
  have hdD : d ∣ D := (y6 d e t D he).mp (by
    rw [hs]
    exact q35 _ _)
  have hDd : D ∣ d := (y6 D E T d hE).mp (by
    rw [← hs]
    exact q35 _ _)
  have heE : e ∣ E := by
    have hv : (-T, E - T) ∈ span (d, d) (-t, e - t) := by
      rw [hs]
      exact q16 _ _
    simpa using v8 d e t (-T, E - T) hv
  have hEe : E ∣ e := by
    have hv : (-t, e - t) ∈ span (D, D) (-T, E - T) := by
      rw [← hs]
      exact q16 _ _
    simpa using v8 D E T (-t, e - t) hv
  have hd_eq := Int.dvd_antisymm hd.le hD.le hdD hDd
  have he_eq := Int.dvd_antisymm he.le hE.le heE hEe
  subst D
  subst E
  have hv : (-T, e - T) ∈ span (d, d) (-t, e - t) := by
    rw [hs]
    exact q16 _ _
  obtain ⟨k, l, hxy⟩ := hv
  have hx := congrArg Prod.fst hxy
  have hy := congrArg Prod.snd hxy
  dsimp [lin] at hx hy
  have hl : l = 1 := mul_right_cancel₀ (ne_of_gt he) (by nlinarith : l * e = 1 * e)
  rw [hl] at hx hy
  have hk : k = 0 := by
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have hp := mul_nonneg (show 0 ≤ -k - 1 by omega) hd.le
      nlinarith
    · exact hk
    · have hp := mul_nonneg (show 0 ≤ k - 1 by omega) hd.le
      nlinarith
  exact ⟨rfl, rfl, by nlinarith⟩

end A368207Lattice

/- A368207DiagonalBasis -/

namespace A368207Lattice

theorem s2 {L : Set V} {u v : V} {d : ℤ}
    (hs : span u v = L) (hn : 0 < det u v) (hd : 0 < d)
    (hm : q75 L (d,d)) :
    ∃ e t : ℤ, 0 < e ∧ 0 ≤ t ∧ t < d ∧ d*e = det u v ∧
      span (d,d) (-t,e-t) = L := by
  obtain ⟨z,hzs,hzd⟩ := q18 hs hm
  let k := (-z.1)/d
  let t := (-z.1)%d
  let e := z.2-z.1
  have ht : 0 ≤ t := Int.emod_nonneg _ hd.ne'
  have htd : t < d := Int.emod_lt_of_pos _ hd
  have hde : d*e = det u v := by
    dsimp [e]
    simpa only [det,mul_sub] using hzd
  have he : 0 < e := by nlinarith only [hde,hd,hn]
  have hcol : lin (d,d) z k 1 = (-t,e-t) := by
    have hdiv := Int.ediv_mul_add_emod (-z.1) d
    apply Prod.ext <;> dsimp [lin,k,t,e] <;> nlinarith only [hdiv]
  have hsp : span (d,d) (-t,e-t) = L := by
    have hh := q52 (d,d) z 1 0 k 1 (by ring)
    rw [lin_one_zero,hcol] at hh
    exact hh.trans hzs
  exact ⟨e,t,he,ht,htd,hde,hsp⟩

theorem r4 {L : Set V} {u v w : V}
    (hs : span u v = L) (hm : q75 L w) (hw : q66 w) :
    ∃ d : ℤ, 0 < d ∧ (q75 L (d,d) ∨ q75 L (-d,d)) := by
  rcases w with ⟨x,y⟩
  change x.natAbs = y.natAbs at hw
  have hxy : |x| = |y| := by
    have hh := congrArg (fun z : ℕ => (z:ℤ)) hw
    simpa only [Int.natCast_natAbs] using hh
  have hy0 : y ≠ 0 := by
    intro hy
    have hx : x=0 := by simpa only [hy,abs_zero,abs_eq_zero] using hxy
    exact hm.2.1 (by simp [hx,hy])
  have hy : 0 < |y| := abs_pos.mpr hy0
  refine ⟨|y|,hy,?_⟩
  have hm' : q75 L (negV (x,y)) := q40 hs hm
  by_cases hx : 0≤x
  · by_cases hy' : 0≤y
    · have he : x=y := by simpa only [abs_of_nonneg hx,abs_of_nonneg hy'] using hxy
      left
      simpa only [he,abs_of_nonneg hy'] using hm
    · have he : x = -y := by simpa only [abs_of_nonneg hx,abs_of_neg (lt_of_not_ge hy')] using hxy
      right
      simpa only [negV,he,abs_of_neg (lt_of_not_ge hy'),neg_neg] using hm'
  · by_cases hy' : 0≤y
    · have he : -x = y := by simpa only [abs_of_neg (lt_of_not_ge hx),abs_of_nonneg hy'] using hxy
      right
      have hxe : x = -y := by omega
      simpa only [hxe,abs_of_nonneg hy'] using hm
    · have he : x=y := by simpa only [abs_of_neg (lt_of_not_ge hx),abs_of_neg (lt_of_not_ge hy'),neg_inj] using hxy
      left
      simpa only [negV,he,abs_of_neg (lt_of_not_ge hy')] using hm'

theorem y7 {L : Set V} {w z : V}
    (hw : q75 L w) (hz : q75 L z) : q77 w = q77 z :=
  le_antisymm (hw.2.2 z hz.1 hz.2.1) (hz.2.2 w hw.1 hw.2.1)

theorem q6 {L : Set V} {d D : ℤ}
    (hd : 0 < d) (hD : 0 < D)
    (hm : q75 L (d,d)) (hM : q75 L (-D,D)) : d=D := by
  have hh := y7 hm hM
  have he : d.natAbs=D.natAbs := by simpa [q77] using hh
  exact (Int.natAbs_inj_of_nonneg_of_nonneg hd.le hD.le).mp he

theorem q06 {L : Set V} (hm : ¬q80 L ∧ ¬q79 L) :
    ¬q80 (q70 '' L) ∧ ¬q79 (q70 '' L) := by
  constructor
  · intro h
    exact hm.2 (by simpa only [image_reflect_reflect] using q27 h)
  · intro h
    exact hm.1 (by simpa only [image_reflect_reflect] using q24 h)

theorem r5 {L : Set V} {u v : V} {d : ℤ}
    (hs : span u v = L) (hn : 0 < det u v) (hd : 0 < d)
    (hm : q75 L (d,d)) (hmiss : ¬q80 L ∧ ¬q79 L) :
    ∃ e t : ℤ, 0 < e ∧ 0 ≤ t ∧ t < d ∧ d*e = det u v ∧
      (d < e ∧ (t=0 → 2*d≤e) ∧ (0<t → t<e-d)) ∧
      span (d,d) (-t,e-t) = L := by
  obtain ⟨e,t,he,ht0,htd,hde,hsp⟩ := s2 hs hn hd hm
  have hall := (q2 hs hn).mp hmiss
  have hg := (s0 d e t hd he ht0 htd).mp
    ⟨by simpa only [hsp] using hm,by simpa only [hsp] using hall⟩
  exact ⟨e,t,he,ht0,htd,hde,hg,hsp⟩

theorem u4 (d e t : ℤ)
    (hd : 0<d) (he : 0<e) (ht0 : 0≤t) (htd : t<d)
    (hg : d<e ∧ (t=0 → 2*d≤e) ∧ (0<t → t<e-d)) :
    ¬q80 (span (d,d) (-t,e-t)) ∧ ¬q79 (span (d,d) (-t,e-t)) := by
  have hp : 0 < det (d,d) (-t,e-t) := by
    have hh := mul_pos hd he
    dsimp [det]
    nlinarith only [hh]
  exact (q2 rfl hp).mpr
    ((s0 d e t hd he ht0 htd).mpr hg).2

theorem r6 {L : Set V} {u v : V}
    (hs : span u v = L) (hn : 0 < det u v) (hmiss : ¬q80 L ∧ ¬q79 L) :
    ∃ d e t : ℤ, 0<d ∧ 0<e ∧ 0≤t ∧ t<d ∧ d*e=det u v ∧
      (d<e ∧ (t=0 → 2*d≤e) ∧ (0<t → t<e-d)) ∧
      (span (d,d) (-t,e-t)=L ∨ q70 '' span (d,d) (-t,e-t)=L) := by
  obtain ⟨w,hm⟩ := q09 hs hn.ne'
  have hall := (q2 hs hn).mp hmiss
  obtain ⟨d,hd,hpos | hneg⟩ := r4 hs hm (hall w hm)
  · obtain ⟨e,t,he,ht0,htd,hde,hg,hsp⟩ := r5 hs hn hd hpos hmiss
    exact ⟨d,e,t,hd,he,ht0,htd,hde,hg,Or.inl hsp⟩
  · have hbs := q21 hs
    have hn' : 0<det (q70 v) (q70 u) := by rw [hbs.2]; exact hn
    have hm' : q75 (q70 '' L) (d,d) := by
      have hh := q01 (q40 hs hneg)
      simpa only [q70,negV,neg_neg] using hh
    obtain ⟨e,t,he,ht0,htd,hde,hg,hsp⟩ :=
      r5 hbs.1 hn' hd hm' (q06 hmiss)
    refine ⟨d,e,t,hd,he,ht0,htd,hde.trans hbs.2,hg,Or.inr ?_⟩
    rw [hsp,image_reflect_reflect]

end A368207Lattice

/- A368207MissingCard -/

/-!
Missing lattices are parametrized by a shortest positive or negative diagonal.
For a fixed determinant, a positive diagonal basis is uniquely specified by a
divisor and one of `z4`. Reflection gives the negative orientation.
The two orientations coincide precisely for the diamond lattices of determinant
`2 * d ^ 2`; subtracting that overlap gives the scalar function `q73`.
-/

namespace A368207Lattice

open Finset A368207Boundary

abbrev q41 (n : ℕ) :=
  Σ d : {d : ℕ // d ∈ n.divisors},
    {t : ℕ // t ∈ z4 d.val (n / d.val)}

def q53 {n : ℕ} (x : q41 n) : q74 n :=
  ⟨span ((x.1.val : ℤ), (x.1.val : ℤ))
      (-(x.2.val : ℤ), (n / x.1.val : ℕ) - (x.2.val : ℤ)),
    ((x.1.val : ℤ), (x.1.val : ℤ)),
    (-(x.2.val : ℤ), (n / x.1.val : ℕ) - (x.2.val : ℤ)), rfl, by
      have hm : (x.1.val : ℤ) * (n / x.1.val : ℕ) = (n : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors x.1.property)
      simp only [Int.natCast_ediv] at hm
      dsimp [det]
      nlinarith only [hm]⟩

theorem y4 {n : ℕ} (x : q41 n) :
    0 < (x.1.val : ℤ) ∧ 0 < ((n / x.1.val : ℕ) : ℤ) ∧
      0 ≤ (x.2.val : ℤ) ∧ (x.2.val : ℤ) < (x.1.val : ℤ) ∧
      ((x.1.val : ℤ) < (n / x.1.val : ℕ) ∧
        ((x.2.val : ℤ) = 0 → 2 * (x.1.val : ℤ) ≤ (n / x.1.val : ℕ)) ∧
        (0 < (x.2.val : ℤ) → (x.2.val : ℤ) < (n / x.1.val : ℕ) - (x.1.val : ℤ))) := by
  have hd := Nat.pos_of_mem_divisors x.1.property
  obtain ⟨ht, hde, hz, hp⟩ := (s8 _ _ _).mp x.2.property
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro h
    have hh := hz (by omega)
    omega
  · intro h
    have hh := hp (by omega)
    omega

theorem v0 (n : ℕ) : Function.Injective (@q53 n) := by
  intro x y hxy
  obtain ⟨hxd, hxe, hxt0, hxtd, hxg⟩ := y4 x
  obtain ⟨hyd, hye, hyt0, hytd, hyg⟩ := y4 y
  have hs := congrArg Subtype.val hxy
  have hh := w7 _ _ _ _ _ _ hxd hxe hyd hye hxt0 hxtd hyt0 hytd hs
  have hd : x.1 = y.1 := Subtype.ext (Int.natCast_inj.mp hh.1)
  cases x with
  | mk d t =>
    cases y with
    | mk e s =>
      dsimp at hd
      subst e
      have ht : t = s := Subtype.ext (Int.natCast_inj.mp hh.2.2)
      subst s
      rfl

theorem z2 (n : ℕ) : Nat.card (q41 n) = q25 n := by
  rw [Nat.card_eq_fintype_card]
  simp only [q41, Fintype.card_sigma, Fintype.card_coe]
  exact Finset.sum_coe_sort n.divisors (fun d => (z4 d (n / d)).card)

theorem t7 (n : ℕ) :
    2 * Nat.card (q41 n) = q73 n + z7 n := by
  rw [z2]
  exact t4 n

theorem w6 {n : ℕ} (x : q41 n) :
    ¬ q80 (q53 x).val ∧ ¬ q79 (q53 x).val := by
  obtain ⟨hd, he, ht0, htd, hg⟩ := y4 x
  exact u4 _ _ _ hd he ht0 htd hg

theorem x2 {n : ℕ} (x : q41 n) :
    q75 (q53 x).val ((x.1.val : ℤ), (x.1.val : ℤ)) := by
  obtain ⟨hd, he, ht0, htd, hg⟩ := y4 x
  exact ((s0 _ _ _ hd he ht0 htd).mpr hg).1

theorem q0
    (d e t D E T : ℤ)
    (hd : 0 < d) (he : 0 < e) (ht0 : 0 ≤ t) (htd : t < d)
    (hD : 0 < D) (hE : 0 < E) (hT0 : 0 ≤ T) (hTD : T < D)
    (hg : d < e ∧ (t = 0 → 2 * d ≤ e) ∧ (0 < t → t < e - d))
    (hG : D < E ∧ (T = 0 → 2 * D ≤ E) ∧ (0 < T → T < E - D))
    (hs : span (d, d) (-t, e - t) = q70 '' span (D, D) (-T, E - T)) :
    t = 0 ∧ e = 2 * d := by
  have hm := ((s0 d e t hd he ht0 htd).mpr hg).1
  have hM := ((s0 D E T hD hE hT0 hTD).mpr hG).1
  have hneg : q75 (span (d, d) (-t, e - t)) (-D, D) := by
    have hh := q01 hM
    rw [← hs] at hh
    have hh' := q40 rfl hh
    simpa only [q70, negV, neg_neg] using hh'
  have hrad := q6 hd hD hm hneg
  subst D
  exact (r2 d e t hd he ht0 htd hg).mp hneg

theorem x9 (d : ℤ) :
    q70 '' span (d, d) (0, 2 * d) = span (d, d) (0, 2 * d) := by
  have hsp := q52 (d, d) (0, 2 * d) 0 (-1) 1 (-1) (by norm_num)
  have h₁ : lin (d, d) (0, 2 * d) 0 (-1) = (0, -(2 * d)) := by
    apply Prod.ext <;> dsimp [lin] <;> ring
  have h₂ : lin (d, d) (0, 2 * d) 1 (-1) = (d, -d) := by
    apply Prod.ext <;> dsimp [lin] <;> ring
  rw [h₁, h₂] at hsp
  rw [x6, q63]
  simpa only [q70, neg_zero] using hsp

theorem r8 {n : ℕ} (hn : 0 < n)
    (d e t : ℤ) (hd : 0 < d) (he : 0 < e) (ht0 : 0 ≤ t) (htd : t < d)
    (hprod : d * e = (n : ℤ))
    (hg : d < e ∧ (t = 0 → 2 * d ≤ e) ∧ (0 < t → t < e - d)) :
    ∃ x : q41 n, (q53 x).val = span (d, d) (-t, e - t) := by
  let D := d.toNat
  let E := e.toNat
  let T := t.toNat
  have hD : (D : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hE : (E : ℤ) = e := Int.toNat_of_nonneg he.le
  have hT : (T : ℤ) = t := Int.toNat_of_nonneg ht0
  have hDp : 0 < D := by omega
  have hprodN : D * E = n := by
    exact_mod_cast (show (D : ℤ) * (E : ℤ) = (n : ℤ) by rw [hD, hE]; exact hprod)
  have hDm : D ∈ n.divisors := Nat.mem_divisors.mpr ⟨⟨E, hprodN.symm⟩, hn.ne'⟩
  have hdiv : n / D = E := by rw [← hprodN, Nat.mul_div_right _ hDp]
  have hres : T ∈ z4 D (n / D) := by
    rw [hdiv, s8]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro h
      have hh := hg.2.1 (by omega)
      omega
    · intro h
      have hh := hg.2.2 (by omega)
      omega
  refine ⟨⟨⟨D, hDm⟩, ⟨T, hres⟩⟩, ?_⟩
  change span ((D : ℤ), (D : ℤ)) (-(T : ℤ), (n / D : ℕ) - (T : ℤ)) = _
  rw [hdiv, hD, hE, hT]

def y8 (n : ℕ) : Set (q74 n) := Set.range (@q53 n)

def y0 (n : ℕ) : Set (q74 n) :=
  Set.range (fun x : q41 n => q14 (q53 x))

def q04 (n : ℕ) : Set (q74 n) :=
  {L | ¬ q80 L.val ∧ ¬ q79 L.val}

theorem s1 {n : ℕ} (hn : 0 < n) :
    q04 n = y8 n ∪ y0 n := by
  ext L
  constructor
  · intro hmiss
    obtain ⟨u, v, hs, hdet⟩ := L.property
    have hp : 0 < det u v := by rw [hdet]; exact_mod_cast hn
    obtain ⟨d, e, t, hd, he, ht0, htd, hde, hg, hspan⟩ :=
      r6 hs hp hmiss
    obtain ⟨x, hx⟩ := r8 hn d e t hd he ht0 htd (hde.trans hdet) hg
    rcases hspan with hsp | hsp
    · exact Or.inl ⟨x, Subtype.ext (hx.trans hsp)⟩
    · exact Or.inr ⟨x, Subtype.ext (by change q70 '' (q53 x).val = L.val; rw [hx, hsp])⟩
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact w6 x
    · exact q06 (w6 x)

theorem t9 (n : ℕ) :
    (y8 n).ncard = Nat.card (q41 n) :=
  Set.ncard_range_of_injective (v0 n)

theorem u2 (n : ℕ) :
    (y0 n).ncard = Nat.card (q41 n) :=
  Set.ncard_range_of_injective ((s3 n).comp (v0 n))

abbrev q51 (n : ℕ) := {d : ℕ // d ∈ n.divisors.filter (fun d => n = 2 * d ^ 2)}

theorem w3 {n : ℕ} (x : q51 n) : x.val ∈ n.divisors :=
  (Finset.mem_filter.mp x.property).1

theorem v3 {n : ℕ} (x : q51 n) : 0 < x.val :=
  Nat.pos_of_mem_divisors (w3 x)

theorem v5 {n : ℕ} (x : q51 n) : n / x.val = 2 * x.val := by
  have hm := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (w3 x))
  have hs := (Finset.mem_filter.mp x.property).2
  apply Nat.eq_of_mul_eq_mul_left (v3 x)
  nlinarith only [hm, hs]

def y1 {n : ℕ} (x : q51 n) : q41 n :=
  ⟨⟨x.val, w3 x⟩, ⟨0, by
    change (0 : ℕ) ∈ z4 x.val (n / x.val)
    rw [s8, v5 x]
    have hp := v3 x
    refine ⟨hp, by omega, ?_, ?_⟩
    · intro _
      omega
    · intro h
      omega⟩⟩

def q58 {n : ℕ} (x : q51 n) : q74 n := q53 (y1 x)

theorem q20 {n : ℕ} (x : q51 n) :
    (q58 x).val = span ((x.val : ℤ), (x.val : ℤ)) (0, 2 * (x.val : ℤ)) := by
  change span ((x.val : ℤ), (x.val : ℤ)) (-(0 : ℤ), (n / x.val : ℕ) - (0 : ℤ)) = _
  rw [v5 x]
  simp only [neg_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat]

theorem v2 (n : ℕ) : Function.Injective (@q58 n) := by
  intro x y h
  have hd := v0 n h
  exact Subtype.ext (congrArg (fun z : q41 n => z.1.val) hd)

theorem x8 {n : ℕ} (x : q51 n) :
    q14 (q58 x) = q58 x := by
  apply Subtype.ext
  change q70 '' (q58 x).val = (q58 x).val
  rw [q20, x9]

theorem q1 (n : ℕ) :
    y8 n ∩ y0 n = Set.range (@q58 n) := by
  ext L
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    obtain ⟨hd, he, ht0, htd, hg⟩ := y4 x
    obtain ⟨hD, hE, hT0, hTD, hG⟩ := y4 y
    have hs := congrArg Subtype.val (hx.trans hy.symm)
    have hb := q0 _ _ _ _ _ _ hd he ht0 htd hD hE hT0 hTD hg hG hs
    have ht : x.2.val = 0 := by exact_mod_cast hb.1
    have heq : n / x.1.val = 2 * x.1.val := by exact_mod_cast hb.2
    have hm := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors x.1.property)
    have hn : n = 2 * x.1.val ^ 2 := by rw [heq] at hm; nlinarith only [hm]
    let z : q51 n := ⟨x.1.val, Finset.mem_filter.mpr ⟨x.1.property, hn⟩⟩
    refine ⟨z, ?_⟩
    have hz : q58 z = q53 x := by
      apply Subtype.ext
      rw [q20]
      change span ((x.1.val : ℤ), (x.1.val : ℤ)) (0, 2 * (x.1.val : ℤ)) =
        span ((x.1.val : ℤ), (x.1.val : ℤ)) (-(x.2.val : ℤ), (n / x.1.val : ℕ) - (x.2.val : ℤ))
      rw [ht, heq]
      simp only [Nat.cast_zero, neg_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
    exact hz.trans hx
  · rintro ⟨x, rfl⟩
    exact ⟨⟨y1 x, rfl⟩, ⟨y1 x, x8 x⟩⟩

theorem r7 (n : ℕ) :
    (y8 n ∩ y0 n).ncard = z7 n := by
  rw [q1,
    Set.ncard_range_of_injective (v2 n), Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

theorem missing_lattice_card {n : ℕ} (hn : 0 < n) :
    Nat.card {L : q74 n // ¬ q80 L.val ∧ ¬ q79 L.val} = q73 n := by
  have hp : (y8 n).Finite := Set.finite_range _
  have hm : (y0 n).Finite := Set.finite_range _
  have hc := Set.ncard_union_add_ncard_inter (y8 n) (y0 n) hp hm
  rw [← s1 hn, r7,
    t9, u2] at hc
  have hd := t7 n
  change (q04 n).ncard = q73 n
  omega

end A368207Lattice

namespace A368207Final

theorem divisor_identity : OMA.R_oeis_a368207_R1.H1 := by
  intro n hn
  have hc := A368207Lattice.two_color_count hn
  have hm := A368207Lattice.missing_lattice_card hn
  have hi := A368207AxisCard.colored_intersection_card hn
  have hb := A368207Boundary.boundary_identity n
  rw [hm] at hc
  change 2 * (A368207Lattice.representations n).card =
    ArithmeticFunction.sigma 1 n + A368207Boundary.correction n
  omega

end A368207Final

theorem OMA.solution : OMA.R_oeis_a368207_R1.H1 := A368207Final.divisor_identity
