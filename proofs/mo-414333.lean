import OMAStatements.S_mo_414333
open CategoryTheory

namespace Counter

lemma nt {G : Type} [Group G] (V : FDRep ℂ G) [Simple V] : Nontrivial V := by
  by_contra! h
  apply CategoryTheory.id_nonzero V
  apply Action.Hom.ext
  apply InducedCategory.hom_ext
  ext w
  exact Subsingleton.elim _ _

lemma form {G : Type} [Group G] [Fintype G] (V : FDRep ℂ G) [Simple V]
    (hV : ∀ g, (V.character g).im = 0) :
    ∃ F : V →ₗ[ℂ] Module.Dual ℂ V, F ≠ 0 ∧
      ∀ g v w, F (V.ρ g v) (V.ρ g w) = F v w := by
  classical
  letI := nt V
  let W := FDRep.of (Representation.dual V.ρ)
  have hcard : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
  letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard
  have hf := FDRep.scalar_product_char_eq_finrank_equivariant V W
  change (Nat.card G : ℂ)⁻¹ * ∑ g : G, (FDRep.of (Representation.dual V.ρ)).character g * V.character g⁻¹ = _ at hf
  simp_rw [FDRep.char_dual] at hf
  have hs : (∑ g : G, V.character g⁻¹ * V.character g⁻¹) ≠ 0 := by
    intro hh
    have e := congrArg Complex.re hh
    change (Complex.reCLM (∑ g : G, V.character g⁻¹ * V.character g⁻¹)) = 0 at e
    rw [map_sum] at e
    have e2 (g : G) : Complex.reCLM (V.character g⁻¹ * V.character g⁻¹) = (V.character g⁻¹).re ^ 2 := by
      change (_ * _ : ℂ).re = _
      rw [Complex.mul_re, hV, mul_zero, sub_zero, pow_two]
    simp_rw [e2] at e
    have hp : 0 < (∑ g : G, (V.character g⁻¹).re ^ 2) := by
      apply Finset.sum_pos' (fun g _ => sq_nonneg _)
      refine ⟨1, Finset.mem_univ _, ?_⟩
      simp only [inv_one, FDRep.char_one, Complex.natCast_re]
      exact pow_pos (by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V))) _
    exact hp.ne' e
  have hn : Module.finrank ℂ (V ⟶ W) ≠ 0 := by
    intro e
    rw [e, Nat.cast_zero] at hf
    exact (mul_ne_zero (inv_ne_zero hcard) hs) hf
  letI : Nontrivial (V ⟶ W) := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨f, hfn⟩ := exists_ne (0 : V ⟶ W)
  refine ⟨f.hom.hom.hom, ?_, ?_⟩
  · intro e
    apply hfn
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    ext v w
    exact congrArg (fun k : V →ₗ[ℂ] Module.Dual ℂ V => k v w) e
  · intro g v w
    have e := congrArg (fun k : V.V ⟶ W.V => k.hom.hom v) (f.comm g)
    change f.hom.hom.hom (V.ρ g v) = Representation.dual V.ρ g (f.hom.hom.hom v) at e
    rw [e, Representation.dual_apply]
    change f.hom.hom.hom v ((V.ρ g⁻¹ * V.ρ g) w) = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl

lemma rho_mul {G : Type} [Group G] (V : FDRep ℂ G) (g h : G) (w : V) :
    V.ρ (g*h) w = V.ρ g (V.ρ h w) := by rw [map_mul]; rfl

lemma commonEig {G : Type} [Group G] [Fintype G] (V : FDRep ℂ G) [Simple V]
    (A : Subgroup G) (hcomm : ∀ a ∈ A, ∀ b ∈ A, a*b = b*a) :
    ∃ v : V, v ≠ 0 ∧ ∀ a ∈ A, ∃ c : ℂ, V.ρ a v = c • v := by
  classical
  letI := nt V
  letI : Fintype A := Fintype.ofFinite A
  have base (s : Finset A) : ∃ S : Submodule ℂ V, S ≠ ⊥ ∧
      (∀ g ∈ A, ∀ w ∈ S, V.ρ g w ∈ S) ∧
      ∀ a ∈ s, ∃ c : ℂ, ∀ w ∈ S, V.ρ (a : G) w = c • w := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤, top_ne_bot, by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨S,hS,st,he⟩ := ih
      letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
      let L : Module.End ℂ S := (V.ρ (a : G)).restrict (st a a.property)
      obtain ⟨c,hc⟩ := L.exists_eigenvalue
      let D := Module.End.eigenspace (V.ρ (a : G)) c ⊓ S
      refine ⟨D, ?_, ?_, ?_⟩
      · obtain ⟨w,hw,hwn⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hc)
        apply (Submodule.ne_bot_iff _).mpr
        refine ⟨(w : V), ⟨?_,w.property⟩, ?_⟩
        · exact Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw))
        · intro hh
          exact hwn (Subtype.ext hh)
      · intro g hg w hw
        have hh := Module.End.mem_eigenspace_iff.mp hw.1
        refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, st g hg w hw.2⟩
        rw [← rho_mul, hcomm _ a.property _ hg, rho_mul, hh, map_smul]
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ⟨c, fun w hw => Module.End.mem_eigenspace_iff.mp hw.1⟩
        · obtain ⟨d,hd⟩ := he b hb
          exact ⟨d, fun w hw => hd w hw.2⟩
  obtain ⟨S,hS,_,h⟩ := base Finset.univ
  obtain ⟨v,hv,hvn⟩ := (Submodule.ne_bot_iff _).mp hS
  exact ⟨v,hvn,fun a ha => by obtain ⟨c,hc⟩ := h ⟨a,ha⟩ (Finset.mem_univ _); exact ⟨c,hc v hv⟩⟩

lemma orbit_span {G : Type} [Group G] (V : FDRep ℂ G) [Simple V] (v : V) (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun g : G => V.ρ g v) = ⊤ := by
  let S := Submodule.span ℂ (Set.range fun g : G => V.ρ g v)
  have stable (g : G) (w : V) (hw : w ∈ S) : V.ρ g w ∈ S := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k,rfl⟩ := hw
      apply Submodule.subset_span
      exact ⟨g*k, rho_mul V g k v⟩
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using S.add_mem hx hy
    | smul c x _ hx => simpa only [map_smul] using S.smul_mem c hx
  let r : Representation ℂ G S := {
    toFun := fun g => (V.ρ g).restrict (stable g)
    map_one' := by ext w; change V.ρ 1 (w : V) = _; rw [map_one]; rfl
    map_mul' := by intro a b; ext w; exact rho_mul V a b w }
  let f : FDRep.of r ⟶ V := ⟨⟨ModuleCat.ofHom S.subtype⟩, by intro g; ext w; rfl⟩
  have hm : Mono f := by
    constructor
    intro Z a b h
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    ext w
    exact congrArg (fun k : Z ⟶ V => k.hom.hom.hom w) h
  have hne : f ≠ 0 := by
    intro h
    have hvS : v ∈ S := Submodule.subset_span ⟨1, by simp⟩
    apply hv
    exact congrArg (fun k : FDRep.of r ⟶ V => k.hom.hom.hom ⟨v,hvS⟩) h
  letI : IsIso f := (Simple.mono_isIso_iff_nonzero f).mpr hne
  apply top_unique
  intro w _
  have e := congrArg (fun k : V ⟶ V => k.hom.hom.hom w) (IsIso.inv_hom_id f)
  change ((inv f).hom.hom.hom w : S).val = w at e
  rw [← e]
  exact ((inv f).hom.hom.hom w : S).property

lemma orbit_zero {G : Type} [Group G] (V : FDRep ℂ G) [Simple V] {v : V} (hv : v ≠ 0)
    {W : Type} [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W)
    (h : ∀ g, L (V.ρ g v) = 0) : L = 0 := by
  have hsub : Submodule.span ℂ (Set.range fun g : G => V.ρ g v) ≤ L.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact LinearMap.mem_ker.mpr (h g))
  rw [orbit_span V v hv] at hsub
  ext w
  exact LinearMap.mem_ker.mp (hsub (Submodule.mem_top : w ∈ (⊤ : Submodule ℂ V)))

lemma criterion {G : Type} [Group G] [Fintype G] (A : Subgroup G) (x : G)
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, a*b = b*a)
    (hnorm : ∀ g a, a ∈ A → ∃ b ∈ A, g*a = b*g)
    (hsol : ∀ g : G, ∃ b ∈ A, ∃ c ∈ A, g*b = c*g ∧ c*b = x) :
    x ∈ OMA.S_mo_414333.realKernel G := by
  intro V hV hrV
  obtain ⟨F,hF,hFi⟩ := form V hrV
  have fix (v : V) (hv : v ≠ 0) (he : ∀ a ∈ A, ∃ c : ℂ, V.ρ a v = c • v) : V.ρ x v = v := by
    have hFv : F v ≠ 0 := by
      intro hz
      apply hF
      apply orbit_zero V hv F
      intro g
      ext w
      have e := hFi g v (V.ρ g⁻¹ w)
      rw [← rho_mul, mul_inv_cancel, map_one, hz] at e
      exact e
    obtain ⟨g,hg⟩ : ∃ g, F v (V.ρ g v) ≠ 0 := by
      by_contra! hn
      exact hFv (orbit_zero V hv (F v) hn)
    obtain ⟨b,hb,c,hc,e,hx⟩ := hsol g
    obtain ⟨r,hr⟩ := he b hb
    obtain ⟨s,hs⟩ := he c hc
    have he' : V.ρ c (V.ρ g v) = r • V.ρ g v := by
      rw [← rho_mul, ← e, rho_mul, hr, map_smul]
    have ef := hFi c v (V.ρ g v)
    rw [hs, he'] at ef
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at ef
    have hsr : s*r = 1 := mul_right_cancel₀ hg (by simpa only [mul_assoc, mul_left_comm, mul_comm, one_mul] using ef)
    rw [← hx, rho_mul, hr, map_smul, hs, smul_smul, mul_comm r s, hsr, one_smul]
  obtain ⟨v,hv,hev⟩ := commonEig V A hcomm
  have hz : V.ρ x - 1 = 0 := by
    apply orbit_zero V hv
    intro g
    change V.ρ x (V.ρ g v) - V.ρ g v = 0
    apply sub_eq_zero.mpr
    apply fix
    · intro h
      have h' := congrArg (V.ρ g⁻¹) h
      rw [← rho_mul, inv_mul_cancel, map_one, map_zero] at h'
      exact hv h'
    · intro a ha
      obtain ⟨b,hb,e⟩ := hnorm g⁻¹ a ha
      obtain ⟨r,hr⟩ := hev b hb
      have ee : a*g = g*b := by
        calc
          a*g = g*((g⁻¹*a)*g) := by group
          _ = g*b := by rw [e]; group
      exact ⟨r, by rw [← rho_mul, ee, rho_mul, hr, map_smul]⟩
  exact sub_eq_zero.mp hz

abbrev R := ZMod 512
abbrev T := ZMod 128

def s (i : T) : R := 3 ^ i.val

set_option maxRecDepth 4096 in
lemma spow : (3 : R) ^ 128 = 1 := by decide

set_option maxRecDepth 4096 in
lemma spow_ne : (3 : R) ^ 64 ≠ 1 := by decide

@[simp] lemma s0 : s 0 = 1 := by simp [s]

lemma sadd (i j : T) : s (i+j) = s i * s j := by
  simp only [s, ZMod.val_add, ← pow_add]
  have hh := Nat.mod_add_div (i.val + j.val) 128
  conv_rhs => rw [← hh, pow_add, pow_mul, spow, one_pow, mul_one]

lemma s_eq_one (i : T) (hi : s i = 1) : i = 0 := by
  have h : orderOf (3 : R) = 128 := by
    obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one spow : orderOf (3 : R) ∣ 2^7)
    by_cases hk' : k = 7
    · subst k; exact he
    · exfalso
      apply spow_ne
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [he]
      exact pow_dvd_pow _ (show k ≤ 6 by omega)
  have hd := orderOf_dvd_of_pow_eq_one hi
  rw [h] at hd
  have hval := ZMod.val_lt i
  have hz : i.val = 0 := by omega
  simpa using congrArg (fun n : ℕ => (n : T)) hz

lemma solve4 (n : ℕ) : ∃ v : R, (1 + (3 : R)^n) * v = 4 := by
  let c := ZMod.castHom (show 8 ∣ 512 by decide) (ZMod 8)
  have h (k : ℕ) : (3 : ZMod 8)^k = 1 ∨ (3 : ZMod 8)^k = 3 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      rcases ih with e | e <;> rw [e]
      · right; simp
      · left; decide
  let b := 1 + (3 : R)^n
  have hb : b.val % 8 = 2 ∨ b.val % 8 = 4 := by
    have hcast : c b = (2 : ZMod 8) ∨ c b = 4 := by
      dsimp only [b]
      simp only [map_add, map_one, map_pow, map_ofNat]
      rcases h n with e | e <;> rw [e]
      · left; decide
      · right; decide
    have eq : (c b).val = b.val % 8 := by
      change ((b.cast : ZMod 8)).val = _
      rw [ZMod.cast_eq_val, ZMod.val_natCast]
    rw [← eq]
    rcases hcast with e | e <;> rw [e] <;> decide
  have aux (a : ℕ) (ha : ¬ 2 ∣ a) : (a : R) * (a : R)⁻¹ = 1 := by
    have hcop := ((Nat.prime_two.coprime_iff_not_dvd.mpr ha).symm.pow_right 9 : a.Coprime 512)
    rw [ZMod.coe_mul_inv_eq_one _ hcop]
  rcases hb with h2 | h4
  · have ha : b.val = 2 * (b.val / 2) := by omega
    have hb' : b = 2 * (↑(b.val / 2) : R) := by
      simpa using congrArg (fun k : ℕ => (k : R)) ha
    use (↑(b.val / 2) : R)⁻¹ * 2
    change b * _ = _
    nth_rw 1 [hb']
    calc
      _ = 4 * ((↑(b.val / 2) : R) * (↑(b.val / 2) : R)⁻¹) := by ring
      _ = 4 := by rw [aux _ (by omega), mul_one]
  · have ha : b.val = 4 * (b.val / 4) := by omega
    have hb' : b = 4 * (↑(b.val / 4) : R) := by
      simpa using congrArg (fun k : ℕ => (k : R)) ha
    use (↑(b.val / 4) : R)⁻¹
    change b * _ = _
    nth_rw 1 [hb']
    rw [mul_assoc, aux _ (by omega), mul_one]

structure G where
  x : R
  y : R
  z : R
  t : T

def prodEquiv : G ≃ R × R × R × T where
  toFun a := (a.x,a.y,a.z,a.t)
  invFun a := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩
  left_inv := by intro a; cases a; rfl
  right_inv := by rintro ⟨a,b,c,d⟩; rfl

instance : Fintype G := Fintype.ofEquiv _ prodEquiv.symm

lemma extG {a b : G} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) (ht : a.t = b.t) : a = b := by
  cases a; cases b; simp_all

def mulG (a b : G) : G := ⟨a.x + s a.t * b.x, a.y + s a.t ^ 2 * b.y,
    a.z + s a.t ^ 3 * b.z + a.x * (s a.t ^ 2 * b.y), a.t+b.t⟩

instance : Group G where
  mul := mulG
  one := ⟨0,0,0,0⟩
  inv a := ⟨-(s (-a.t) * a.x), -(s (-a.t)^2 * a.y),
    s (-a.t)^3 * (a.x*a.y-a.z), -a.t⟩
  mul_assoc a b c := by
    show mulG (mulG a b) c = mulG a (mulG b c)
    apply extG <;> simp only [mulG, sadd]
    · ring
    · ring
    · ring
    · exact add_assoc _ _ _
  one_mul a := by
    show mulG ⟨0,0,0,0⟩ a = a
    apply extG <;> simp [mulG]
  mul_one a := by
    show mulG a ⟨0,0,0,0⟩ = a
    apply extG <;> simp [mulG]
  inv_mul_cancel a := by
    apply extG
    · change -(s (-a.t) * a.x) + s (-a.t) * a.x = 0; ring
    · change -(s (-a.t)^2 * a.y) + s (-a.t)^2 * a.y = 0; ring
    · change s (-a.t)^3 * (a.x*a.y-a.z) + s (-a.t)^3 * a.z + -(s (-a.t)*a.x) * (s (-a.t)^2*a.y) = 0; ring
    · exact neg_add_cancel _

lemma cardG : Fintype.card G = 2^34 := by
  rw [Fintype.card_congr prodEquiv]
  simp [R,T,Fintype.card_prod,ZMod.card]

lemma pg : IsPGroup 2 G := by
  apply IsPGroup.of_card (n := 34)
  simpa [Nat.card_eq_fintype_card] using cardG

lemma mul_eq (a b : G) : a*b = mulG a b := rfl

lemma s1 : s 1 = 3 := by decide

lemma center_sq (a : G) (ha : a ∈ Subgroup.center G) : a^2 = 1 := by
  have hc (b : G) : a*b = b*a := (Subgroup.mem_center_iff.mp ha b).symm
  have hx := congrArg G.x (hc ⟨1,0,0,0⟩)
  simp [mul_eq, mulG, add_comm (1 : R)] at hx
  have ht : a.t = 0 := s_eq_one _ hx
  have hz := congrArg G.z (hc ⟨1,0,0,0⟩)
  have hz' := congrArg G.z (hc ⟨0,1,0,0⟩)
  have ay : a.y = 0 := by simpa [mul_eq, mulG, ht] using hz.symm
  have ax : a.x = 0 := by simpa [mul_eq, mulG, ht] using hz'
  have hw := congrArg G.z (hc ⟨0,0,0,1⟩)
  have ww : a.z = 27 * a.z := by simpa [mul_eq, mulG, ht, ax, ay, s1, show (3 : R)^3 = 27 by decide] using hw
  have h26 : (26 : R) * a.z = 0 := by
    calc
      _ = 27 * a.z - a.z := by ring
      _ = 0 := sub_eq_zero.mpr ww.symm
  have h2 : a.z + a.z = 0 := by
    calc
      _ = (197 : R) * (26 * a.z) := by rw [← mul_assoc, show (197 : R) * 26 = 2 by decide]; ring
      _ = 0 := by rw [h26, mul_zero]
  rw [pow_two, mul_eq]
  change mulG a a = ⟨0,0,0,0⟩
  exact extG (by simp [mulG, ht, ax]) (by simp [mulG, ht, ay]) (by simpa [mulG, ht, ax, ay] using h2) (by simp [mulG, ht])

def A : Subgroup G where
  carrier := {a | a.y = 0 ∧ a.t = 0}
  one_mem' := ⟨rfl,rfl⟩
  mul_mem' := by rintro a b ⟨ha,hat⟩ ⟨hb,hbt⟩; exact ⟨by simp [mul_eq, mulG, ha,hb], by simp [mul_eq,mulG,hat,hbt]⟩
  inv_mem' := by
    rintro a ⟨ha,ht⟩
    change -(s (-a.t)^2 * a.y) = 0 ∧ -a.t = 0
    simp [ha,ht]

def B : Subgroup G where
  carrier := {a | a.x = 0 ∧ a.t = 0}
  one_mem' := ⟨rfl,rfl⟩
  mul_mem' := by rintro a b ⟨ha,hat⟩ ⟨hb,hbt⟩; exact ⟨by simp [mul_eq, mulG, ha,hb], by simp [mul_eq,mulG,hat,hbt]⟩
  inv_mem' := by
    rintro a ⟨ha,ht⟩
    change -(s (-a.t) * a.x) = 0 ∧ -a.t = 0
    simp [ha,ht]

lemma Acomm : ∀ a ∈ A, ∀ b ∈ A, a*b = b*a := by
  rintro a ⟨ha,hat⟩ b ⟨hb,hbt⟩
  apply extG <;> simp [mul_eq, mulG, ha,hat,hb,hbt,add_comm]

lemma Bcomm : ∀ a ∈ B, ∀ b ∈ B, a*b = b*a := by
  rintro a ⟨ha,hat⟩ b ⟨hb,hbt⟩
  apply extG <;> simp [mul_eq, mulG, ha,hat,hb,hbt,add_comm]

def conjA (g a : G) : G := ⟨s g.t * a.x, 0, s g.t^3 * a.z - (s g.t * a.x) * g.y, 0⟩
def conjB (g a : G) : G := ⟨0, s g.t^2 * a.y, s g.t^3 * a.z + g.x * (s g.t^2 * a.y), 0⟩

lemma conjAe (g a : G) (ha : a ∈ A) : g*a = conjA g a*g := by
  obtain ⟨hay,hat⟩ := ha
  apply extG <;> simp [conjA, mul_eq, mulG, hay,hat] <;> ring

lemma conjBe (g a : G) (ha : a ∈ B) : g*a = conjB g a*g := by
  obtain ⟨hax,hat⟩ := ha
  apply extG <;> simp [conjB, mul_eq, mulG, hax,hat] <;> ring

def X : G := ⟨16,0,0,0⟩
def Y : G := ⟨0,16,0,0⟩

lemma Aexists (g : G) : ∃ b ∈ A, ∃ c ∈ A, g*b = c*g ∧ c*b = X := by
  obtain ⟨i,hi⟩ := solve4 g.t.val
  change (1 + s g.t) * i = 4 at hi
  obtain ⟨j,hj⟩ := solve4 (g.t.val*3)
  rw [pow_mul] at hj
  change (1 + s g.t ^ 3) * j = 4 at hj
  let b : G := ⟨4*i,0,j*(s g.t * i) * g.y,0⟩
  have hb : b ∈ A := ⟨rfl,rfl⟩
  refine ⟨b,hb,conjA g b,⟨rfl,rfl⟩,conjAe g b hb,?_⟩
  apply extG <;> simp [mul_eq,mulG,b,conjA,X]
  · calc
      _ = 4 * ((1 + s g.t) * i) := by ring
      _ = 16 := by rw [hi]; decide
  · calc
      _ = ((1 + s g.t^3)*j - 4) * (s g.t * i) * g.y := by ring
      _ = 0 := by rw [hj,sub_self,zero_mul,zero_mul]

lemma Bexists (g : G) : ∃ b ∈ B, ∃ c ∈ B, g*b = c*g ∧ c*b = Y := by
  obtain ⟨i,hi⟩ := solve4 (g.t.val*2)
  rw [pow_mul] at hi
  change (1 + s g.t ^ 2) * i = 4 at hi
  obtain ⟨j,hj⟩ := solve4 (g.t.val*3)
  rw [pow_mul] at hj
  change (1 + s g.t ^ 3) * j = 4 at hj
  let b : G := ⟨0,4*i,-(j*g.x*(s g.t^2*i)),0⟩
  have hb : b ∈ B := ⟨rfl,rfl⟩
  refine ⟨b,hb,conjB g b,⟨rfl,rfl⟩,conjBe g b hb,?_⟩
  apply extG <;> simp [mul_eq,mulG,b,conjB,Y]
  · calc
      _ = 4 * ((1 + s g.t^2) * i) := by ring
      _ = 16 := by rw [hi]; decide
  · calc
      _ = (4 - (1+s g.t^3)*j) * g.x * (s g.t^2*i) := by ring
      _ = 0 := by rw [hj,sub_self,zero_mul,zero_mul]

lemma XYne : X*Y ≠ Y*X := by
  intro h
  have e := congrArg G.z h
  simp [mul_eq,mulG,X,Y,show (16 : R)*16 = 256 by decide] at e
  exact (show (256 : R) ≠ 0 by decide) e

end Counter

open Counter in
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414333.main) := by
  intro h
  have hx := criterion A X Acomm (fun g a ha => ⟨conjA g a, ⟨rfl,rfl⟩, conjAe g a ha⟩) Aexists
  have hy := criterion B Y Bcomm (fun g a ha => ⟨conjB g a, ⟨rfl,rfl⟩, conjBe g a ha⟩) Bexists
  exact XYne (h G pg center_sq X hx Y hy)
