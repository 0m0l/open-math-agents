import OMAStatements.S_mo_273710
import Mathlib

/-!
The three permutations below are the three edge colors of a countable graph.
A vertex has a height modulo four, an upward edge color, and a natural-number index.
The upward edge divides the index by two. The two downward edges encode their
return color in the parity of the new index, so each color acts by an involution.
The height phase is multiplied by i once and by -i twice across the three edges.
-/

open scoped ENNReal
noncomputable section
namespace OMA.SymmetricTree

private abbrev V := Fin 4 × Fin 3 × ℕ
private def parentColor (c : Fin 3) (n : ℕ) := if n%2 = 0 then c+1 else c+2
private def tag (c i : Fin 3) : ℕ := if c=i+1 then 0 else 1

private theorem parent_ne (i : Fin 3) (n : ℕ) : parentColor i n ≠ i := by
  unfold parentColor
  split <;> fin_cases i <;> decide

private theorem tag_parent (i : Fin 3) (n : ℕ) : tag (parentColor i n) i = n%2 := by
  by_cases h : n%2=0
  · simp [tag,parentColor,h]
  · have hh : n%2=1 := by omega
    fin_cases i <;> simp [tag,parentColor,hh]

private theorem up_down (c i : Fin 3) (n : ℕ) (h : c ≠ i) :
    parentColor i (2*n+tag c i) = c ∧ (2*n+tag c i)/2 = n := by
  have table : ∀ c i : Fin 3, c ≠ i → parentColor i (tag c i) = c ∧ tag c i < 2 := by decide
  obtain ⟨eqn,ht⟩ := table c i h
  have he : (2*n+tag c i)%2 = tag c i % 2 := by omega
  exact ⟨by simpa only [parentColor,he] using eqn, by omega⟩

private def step (i : Fin 3) (v : V) : V :=
  if v.2.1 = i then (v.1+1,parentColor i v.2.2,v.2.2/2)
  else (v.1-1,i,2*v.2.2+tag v.2.1 i)

private theorem step_twice (i : Fin 3) : Function.Involutive (step i) := by
  rintro ⟨h,c,n⟩
  by_cases hc : c=i
  · subst c
    simp [step,parent_ne,tag_parent]
    omega
  · obtain ⟨hc',hn⟩ := up_down c i n hc
    simp [step,hc,hc',hn]

private noncomputable def label : V ≃ ℕ :=
  letI := Denumerable.ofEncodableOfInfinite V
  Denumerable.eqv V

private noncomputable def perm (i : Fin 3) : Equiv.Perm ℕ :=
  label.symm.trans (((step_twice i).toPerm (step i)).trans label)

private theorem perm_sq (i : Fin 3) (n : ℕ) : perm i (perm i n) = n := by
  simp only [perm,Equiv.trans_apply,Equiv.symm_apply_apply,Function.Involutive.toPerm]
  exact (congrArg label (step_twice i (label.symm n))).trans (label.apply_symm_apply n)

private def phase (h : Fin 4) : ℂ := ![1,Complex.I,-1,-Complex.I] h
private noncomputable def wave (n : ℕ) := phase (label.symm n).1

private theorem wave_sum (n : ℕ) :
    wave (perm 0 n)+wave (perm 1 n)+wave (perm 2 n) = -Complex.I * wave n := by
  obtain ⟨⟨h,c,k⟩,rfl⟩ := label.surjective n
  simp only [wave,perm,Equiv.trans_apply,Equiv.symm_apply_apply,Function.Involutive.toPerm]
  fin_cases h <;> fin_cases c <;> norm_num [step,phase,Fin.isValue,Complex.I_mul_I] <;> ring_nf <;> simp <;> ring

private abbrev Space (p : ℝ≥0∞) := lp (fun _ : ℕ => ℂ) p

private theorem reindex_mem {p : ℝ≥0∞} (hp : 1 ≤ p) (e : Equiv.Perm ℕ)
    {f : ℕ → ℂ} (hf : Memℓp f p) : Memℓp (fun i => f (e i)) p := by
  by_cases h : p=∞
  · subst p
    obtain ⟨B,hB⟩ := hf.bddAbove
    exact memℓp_infty ⟨B,fun _ ⟨i,hi⟩ => hi ▸ hB ⟨e i,rfl⟩⟩
  · have h' := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) h
    exact memℓp_gen (e.summable_iff.mpr (hf.summable h'))

private noncomputable def pull (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Equiv.Perm ℕ) :
    Space p →L[ℂ] Space p := by
  let F : Space p →ₗ[ℂ] Space p :=
    { toFun := fun f => ⟨fun n => f (e n),reindex_mem Fact.out e (lp.memℓp f)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply F.mkContinuous 1
  intro f
  rw [one_mul]
  by_cases h : p=∞
  · subst p
    exact lp.norm_le_of_forall_le (norm_nonneg f) (fun n => lp.norm_apply_le_norm ENNReal.top_ne_zero f (e n))
  · have h' := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))) h
    simp only [lp.norm_eq_tsum_rpow h']
    exact le_of_eq (congrArg (fun x : ℝ => x^(1/p.toReal)) (e.tsum_eq (fun n => ‖f n‖^p.toReal)))

private noncomputable def adjacency (p : ℝ≥0∞) [Fact (1 ≤ p)] : Space p →L[ℂ] Space p :=
  pull p (perm 0) + pull p (perm 1) + pull p (perm 2)

private theorem adj_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Space p) (n : ℕ) :
    adjacency p f n = f (perm 0 n)+f (perm 1 n)+f (perm 2 n) := rfl

private theorem product_sum {p q : ℝ≥0∞} (h : p⁻¹+q⁻¹=1)
    {f g : ℕ → ℂ} (hf : Memℓp f p) (hg : Memℓp g q) : Summable (fun n => f n*g n) := by
  let : ENNReal.HolderTriple p q 1 := ⟨by simpa using h⟩
  exact (hf.holder 1 hg (fun _ => ContinuousLinearMap.mul ℂ ℂ)
    (fun _ => ContinuousLinearMap.opNorm_mul_le (𝕜 := ℂ) (R := ℂ))).summable_of_one

private theorem symmetric_pair (p q : ℝ≥0∞) (hp : 1 ≤ p) (h : p⁻¹+q⁻¹=1)
    (f g : Space ∞) (hf : Memℓp (f : ℕ → ℂ) p) (hg : Memℓp (g : ℕ → ℂ) q) :
    ∑' n, adjacency ∞ f n*g n = ∑' n, f n*adjacency ∞ g n := by
  have hq : 1 ≤ q := by
    have hqi : q⁻¹ ≤ 1 := h ▸ le_add_self
    simpa using (ENNReal.inv_le_inv.mp (show q⁻¹ ≤ (1:ℝ≥0∞)⁻¹ by simpa using hqi))
  have A (i : Fin 3) := product_sum h (reindex_mem hp (perm i) hf) hg
  have B (i : Fin 3) := product_sum h hf (reindex_mem hq (perm i) hg)
  have swap (i : Fin 3) : (∑' n, f (perm i n)*g n) = ∑' n, f n*g (perm i n) := by
    simpa only [perm_sq] using (perm i).tsum_eq (fun n => f n*g (perm i n))
  simp only [adj_apply,add_mul,mul_add]
  rw [((A 0).add (A 1)).tsum_add (A 2),(A 0).tsum_add (A 1),
      ((B 0).add (B 1)).tsum_add (B 2),(B 0).tsum_add (B 1),swap,swap,swap]

private noncomputable def eigenvector : Space ∞ :=
  ⟨wave,memℓp_infty ⟨1,fun _ ⟨n,hn⟩ => by
    rw [←hn]
    have : ∀ k : Fin 4, ‖phase k‖ ≤ 1 := by intro k; fin_cases k <;> simp [phase]
    exact this _⟩⟩

private theorem nonreal : -Complex.I ∈ spectrum ℂ (adjacency ∞) := by
  let F := adjacency ∞
  have eig : F eigenvector = (-Complex.I) • eigenvector := by
    ext n
    exact wave_sum n
  have nz : eigenvector ≠ 0 := by
    intro h
    have eqn := congrArg (fun f : Space ∞ => f (label (0,0,0))) h
    change phase (label.symm (label (0,0,0))).1 = 0 at eqn
    simp [phase] at eqn
  rw [spectrum.mem_iff]
  rintro ⟨u,hu⟩
  have hz : (u : Space ∞ →L[ℂ] Space ∞) eigenvector = 0 := by
    rw [hu]
    change (-Complex.I) • eigenvector - F eigenvector = 0
    rw [eig,sub_self]
  apply nz
  calc
    eigenvector = (↑(u⁻¹*u) : Space ∞ →L[ℂ] Space ∞) eigenvector := by simp
    _ = (↑u⁻¹ : Space ∞ →L[ℂ] Space ∞) ((↑u : Space ∞ →L[ℂ] Space ∞) eigenvector) := rfl
    _ = 0 := by rw [hz,map_zero]

theorem counterexample : ¬ (type_of% @OMA.S_mo_273710.main) := by
  intro claim
  have reserve (p : ℝ≥0∞) (hp : 1 ≤ p) (f : Space ∞) (hf : Memℓp (f : ℕ → ℂ) p) :
      Memℓp (adjacency ∞ f : ℕ → ℂ) p :=
    ((reindex_mem hp (perm 0) hf).add (reindex_mem hp (perm 1) hf)).add (reindex_mem hp (perm 2) hf)
  have restricts (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Space p) (g : Space ∞)
      (eqn : ∀ n, g n = f n) (n : ℕ) : adjacency p f n = adjacency ∞ g n := by
    simp only [adj_apply,eqn]
  have conclusion := claim (adjacency ∞) reserve (fun p _ => ⟨adjacency p,restricts p⟩)
    (fun p q hp _ h => symmetric_pair p q hp h)
    (fun f g h n => by simp only [adj_apply,h,map_add])
    ∞ (by norm_num) (adjacency ∞) (restricts ∞) (-Complex.I) nonreal
  norm_num at conclusion

end OMA.SymmetricTree

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273710.main) := OMA.SymmetricTree.counterexample
