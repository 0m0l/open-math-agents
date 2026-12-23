import OMAStatements.S_mo_112469
import Mathlib

namespace OMA.R_mo_112469_R1
open OMA.S_mo_112469 Set

private theorem sign_index {r m : ℤ} (hr : 0 ≤ r) (hm : r < m) (k : ℤ) :
    0 ≤ r+k*m ↔ 0 ≤ k := by
  have hpos : 0 ≤ m := by omega
  constructor
  · intro h
    by_contra! hn
    have h1 : k+1 ≤ 0 := by omega
    nlinarith only [hm, h, mul_nonpos_of_nonpos_of_nonneg h1 hpos]
  · intro h
    exact add_nonneg hr (mul_nonneg h hpos)

private theorem generator_data {f : Equiv.Perm ℤ} (hf : IsClassTransposition f) :
    (f⁻¹ = f) ∧ IsResidueClassWiseAffine f ∧ (∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) := by
  obtain ⟨r,s,m,n,hr,hrm,hs,hsn,dis,act,fix⟩ := hf
  have atR {x : ℤ} (hx : x ∈ residueClass r m) : ∃ k, r + k*m = x := hx
  have atS {x : ℤ} (hx : x ∈ residueClass s n) : ∃ k, s + k*n = x := hx
  have inv (x : ℤ) : f (f x) = x := by
    by_cases hx : x ∈ residueClass r m
    · obtain ⟨k,rfl⟩ := atR hx
      rw [(act k).1,(act k).2]
    by_cases hy : x ∈ residueClass s n
    · obtain ⟨k,rfl⟩ := atS hy
      rw [(act k).2,(act k).1]
    rw [fix x hx hy,fix x hx hy]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    apply f.injective
    exact (f.apply_symm_apply x).trans (inv x).symm
  · refine ⟨m*n, mul_pos (by omega) (by omega), ?_⟩
    intro t _ _
    by_cases htr : t ∈ residueClass r m
    · obtain ⟨j,rfl⟩ := atR htr
      refine ⟨n*n, s+j*n, fun k => ?_⟩
      rw [show r+j*m+k*(m*n) = r+(j+k*n)*m by ring, (act _).1]
      ring
    by_cases hts : t ∈ residueClass s n
    · obtain ⟨j,rfl⟩ := atS hts
      refine ⟨m*m, r+j*m, fun k => ?_⟩
      rw [show s+j*n+k*(m*n) = s+(j+k*m)*n by ring, (act _).2]
      ring
    refine ⟨m*n,t,fun k => ?_⟩
    rw [fix]
    · ring
    · intro hx
      obtain ⟨j,hj⟩ := atR hx
      exact htr ⟨j-k*n, by linear_combination hj⟩
    · intro hx
      obtain ⟨j,hj⟩ := atS hx
      exact hts ⟨j-k*m, by linear_combination hj⟩
  · intro x
    by_cases hx : x ∈ residueClass r m
    · obtain ⟨k,rfl⟩ := atR hx
      rw [(act k).1,sign_index hs hsn,sign_index hr hrm]
    by_cases hy : x ∈ residueClass s n
    · obtain ⟨k,rfl⟩ := atS hy
      rw [(act k).2,sign_index hr hrm,sign_index hs hsn]
    rw [fix x hx hy]

private theorem compose_affine {f g : Equiv.Perm ℤ} (hf : IsResidueClassWiseAffine f)
    (hg : IsResidueClassWiseAffine g) : IsResidueClassWiseAffine (g*f) := by
  obtain ⟨m,hm,F⟩ := hf
  obtain ⟨n,hn,G⟩ := hg
  refine ⟨m*n, mul_pos hm hn, ?_⟩
  intro r _ _
  obtain ⟨a,b,ab⟩ := F (r%m) (Int.emod_nonneg _ hm.ne') (Int.emod_lt_of_pos _ hm)
  let y := a*(r/m)+b
  obtain ⟨c,d,cd⟩ := G (y%n) (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn)
  refine ⟨c*a, c*(y/n)+d, fun k => ?_⟩
  change g (f (r+k*(m*n))) = _
  have rem (x h : ℤ) : x % h + (x/h)*h = x := Int.emod_add_ediv_mul x h
  rw [show r+k*(m*n) = r%m + (r/m+k*n)*m by linear_combination -(rem r m), ab]
  rw [show a*(r/m+k*n)+b = y%n + (y/n+a*k)*n by dsimp [y]; linear_combination -(rem (a*(r/m)+b) n), cd]
  ring

private theorem forward {f : Equiv.Perm ℤ} (h : f ∈ classTranspositionGroup) :
    IsResidueClassWiseAffine f ∧ ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x := by
  change f ∈ Subgroup.closure {g | IsClassTransposition g} at h
  induction h using Subgroup.closure_induction'' with
  | mem g h => exact (generator_data h).2
  | inv_mem g h => rw [(generator_data h).1]; exact (generator_data h).2
  | one =>
    refine ⟨⟨1, by norm_num, fun r _ _ => ⟨1,r,fun k => by simp [add_comm]⟩⟩, fun _ => Iff.rfl⟩
  | mul g f _ _ hg hf =>
    exact ⟨compose_affine hf.1 hg.1, fun x => (hg.2 (f x)).trans (hf.2 x)⟩

private theorem coord {m : ℕ} [NeZero m] (i : Fin m) (k : ℤ) :
    Int.divModEquiv m ((i.val : ℤ)+k*m) = (k,i) := by
  rw [add_comm]
  exact (Int.divModEquiv m).apply_symm_apply (k,i)

private theorem decompose {m : ℕ} [NeZero m] (x : ℤ) :
    ∃ (i : Fin m) (k : ℤ), (i.val : ℤ)+k*m = x := by
  obtain ⟨⟨k,i⟩,hx⟩ := (Int.divModEquiv m).symm.surjective x
  exact ⟨i,k,by simpa only [Int.divModEquiv_symm_apply, add_comm] using hx⟩

/-- A permutation of the residue labels at a fixed modulus can be implemented
without changing the quotient coordinate. -/
def H1 : Prop := ∀ (m : ℕ), 0 < m → ∀ σ : Equiv.Perm (Fin m),
    ∃ h ∈ classTranspositionGroup, ∀ (i : Fin m) (k : ℤ),
      h ((i.val : ℤ)+k*m) = ((σ i).val : ℤ)+k*m

/-- Every unordered exact covering by normalized arithmetic progressions can
be reached from the uniform covering, preserving the position within each class. -/
def H2 : Prop := ∀ (m : ℕ), 0 < m → ∀ (a b : Fin m → ℤ),
    (∀ i, 0 ≤ b i ∧ b i < a i) →
    (∀ i j, i ≠ j → Disjoint (residueClass (b i) (a i)) (residueClass (b j) (a j))) →
    (∀ x : ℤ, ∃ i, x ∈ residueClass (b i) (a i)) →
    ∃ (g : Equiv.Perm ℤ) (σ : Equiv.Perm (Fin m)), g ∈ classTranspositionGroup ∧
      ∀ i (k : ℤ), g ((i.val : ℤ)+k*m) = b (σ i)+k*a (σ i)

theorem main : H1 → H2 → type_of% @OMA.S_mo_112469.main := by
  intro hlabels hcover f
  refine ⟨forward, ?_⟩
  rintro ⟨⟨m,hm,F⟩,pres⟩
  lift m to ℕ using hm.le
  have hm' : 0 < m := by exact_mod_cast hm
  let : NeZero m := ⟨hm'.ne'⟩
  have data (i : Fin m) := F i.val (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt)
  choose a b ab using data
  have act (i : Fin m) (k : ℤ) : f ((i.val : ℤ)+k*m) = b i+k*a i := by
    rw [ab]; ring
  have bounds (i : Fin m) : 0 ≤ b i ∧ b i < a i := by
    have s := (pres ((i.val : ℤ)+0*m)).2 (by simp)
    have n : ¬ 0 ≤ f ((i.val : ℤ)+(-1)*m) := by
      rw [pres]; have := Int.ofNat_lt.mpr i.isLt; omega
    rw [act] at s n
    omega
  have dis (i j : Fin m) (ne : i ≠ j) :
      Disjoint (residueClass (b i) (a i)) (residueClass (b j) (a j)) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨k,hk⟩ ⟨l,hl⟩
    have src := f.injective (((act i k).trans hk).trans ((act j l).trans hl).symm)
    have pair := congrArg (Int.divModEquiv m) src
    rw [coord,coord] at pair
    exact ne (congrArg Prod.snd pair)
  have covers (x : ℤ) : ∃ i, x ∈ residueClass (b i) (a i) := by
    obtain ⟨i,k,eq⟩ := decompose (m := m) (f.symm x)
    exact ⟨i,k, ((act i k).symm.trans (congrArg f eq)).trans (f.apply_symm_apply x)⟩
  obtain ⟨g,σ,hg,gact⟩ := hcover m hm' a b bounds dis covers
  obtain ⟨h,hh,hact⟩ := hlabels m hm' σ.symm
  have eq : g*h = f := by
    ext x
    obtain ⟨i,k,rfl⟩ := decompose (m := m) x
    rw [Equiv.Perm.mul_apply,hact,gact,Equiv.apply_symm_apply,act]
  exact eq ▸ classTranspositionGroup.mul_mem hg hh

end OMA.R_mo_112469_R1
