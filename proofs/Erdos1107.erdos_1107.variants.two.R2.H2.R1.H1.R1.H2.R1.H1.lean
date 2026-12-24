import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R2_H2_R1_H1_R1_H2_R1

-- Step Erdos1107.erdos_1107.variants.two.R2.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1107.erdos_1107.variants.two.R2.H2.R1.H1.R1.H2.R1
-- Credit: @gjervis-max
-- H1 := let w := fun v : Int × Int × Int => (1 : Int) - 15*(if 25 ∣ v.2.2 then 1 else 0)   ∀ N : Nat, 0 < N → 25 ∣ N → ∀ r : Int, 5 ∣ r → ¬ 25 ∣ r →     let l := (List.range N).map Int.ofNat     let cube := l.flatMap fun a => l.flatMap fun b => l.map fun c => (a,b,c)     let shell := cube.filter fun v => decide ((N : Int) ∣ v.1^2+v.2.1^2+v.2.2^2-r)     (shell.map w).sum = 0

/- Exactly one coordinate is zero modulo 5. Cyclic symmetry therefore
gives a proportion of 1/3 for the last coordinate. A norm-preserving
permutation lifts (x,z) ↦ (x,z+5x) modulo 25 and splits this third
equally among five residues, even when 101 divides the modulus. -/
namespace Bal12
abbrev T := Int × Int × Int
def cube (N : Nat) : List T :=
  let l := (List.range N).map Int.ofNat
  l.flatMap fun a => l.flatMap fun b => l.map fun c => (a,b,c)
def inside (N : Nat) (v : T) := 0 ≤ v.1 ∧ v.1 < (N:Int) ∧ 0 ≤ v.2.1 ∧ v.2.1 < (N:Int) ∧ 0 ≤ v.2.2 ∧ v.2.2 < (N:Int)
def rot (N : Nat) (a d : Int) (v : T) : T := ((a*v.1-d*v.2.2)%(N:Int),v.2.1,(d*v.1+a*v.2.2)%(N:Int))
def q (v : T) := v.1^2+v.2.1^2+v.2.2^2
theorem memCube (N : Nat) (v : T) : v ∈ cube N ↔ inside N v := by
  have h (x : Int) : x ∈ (List.range N).map Int.ofNat ↔ 0 ≤ x ∧ x < (N : Int) := by
    rw [List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      change 0 ≤ (i : Int) ∧ (i : Int) < N
      omega
    · intro hx
      exact ⟨x.toNat, List.mem_range.mpr (by omega), by change (x.toNat : Int) = x; omega⟩
  rcases v with ⟨a, b, c⟩
  simp only [cube, List.mem_flatMap, h, inside]
  constructor
  · rintro ⟨x, hx, y, hy, hz⟩
    obtain ⟨z, hz', he⟩ := List.mem_map.mp hz
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    exact ⟨hx.1, hx.2, hy.1, hy.2, (h z).mp hz'⟩
  · rintro ⟨ha, ha', hb, hb', hc⟩
    exact ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, List.mem_map.mpr ⟨c, (h c).mpr hc, rfl⟩⟩

theorem nodupCube (N : Nat) : (cube N).Nodup := by
  have h : ((List.range N).map Int.ofNat).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun hn he => hn (Int.ofNat_inj.mp he)) List.nodup_range
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro b _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun hn he => hn (congrArg (fun v : T => v.2.2) he)) h
    · refine List.Pairwise.imp ?_ h
      intro b b' hbb x hx y hy he
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨c', _, rfl⟩ := List.mem_map.mp hy
      exact hbb (congrArg (fun v : T => v.2.1) he)
  · refine List.Pairwise.imp ?_ h
    intro a a' haa x hx y hy he
    obtain ⟨b, _, hxb⟩ := List.mem_flatMap.mp hx
    obtain ⟨b', _, hyb⟩ := List.mem_flatMap.mp hy
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hxb
    obtain ⟨c', _, rfl⟩ := List.mem_map.mp hyb
    exact haa (congrArg Prod.fst he)

theorem permSubset {xs ys : List T} (hd : xs.Nodup)
    (hs : ∀ x ∈ xs, x ∈ ys) (hl : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp hl.symm
    subst ys
    exact .nil
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
    have hy := hs a (by simp)
    apply List.Perm.trans _ (List.perm_cons_erase hy).symm
    apply List.Perm.cons
    apply ih ht
    · intro x hx
      have hne : x ≠ a := by rintro rfl; exact ha hx
      exact (List.mem_erase_of_ne hne).mpr (hs x (List.mem_cons_of_mem _ hx))
    · rw [List.length_erase_of_mem hy, ← hl, List.length_cons]
      omega

theorem perm (N : Nat) (f g : T → T) (hf : ∀ v, inside N v → inside N (f v)) (hg : ∀ v, inside N v → g (f v) = v) : ((cube N).map f).Perm (cube N) := by
  refine permSubset ?_ ?_ (List.length_map f)
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (nodupCube N)
    intro a b ha hb hne he
    apply hne
    exact (hg a ((memCube N a).mp ha)).symm.trans
      ((congrArg g he).trans (hg b ((memCube N b).mp hb)))
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact (memCube N _).mpr (hf v ((memCube N _).mp hv))

theorem mod_of_dvd {b n x : Int} (hx : 0 ≤ x) (hx' : x < n)
    (h : n ∣ b - x) : b % n = x :=
  (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.dvd_iff_emod_eq_zero.mp h)).trans (Int.emod_eq_of_lt hx hx')

theorem props (N : Nat) (_hn : 0 < N) (h25 : 25 ∣ N) (a d : Int) (h : (N:Int) ∣ a^2+d^2-1) (ha : 25 ∣ a-1) (hd : 25 ∣ d-5) (v : T) : (inside N v → rot N a (-d) (rot N a d v) = v) ∧ (N:Int) ∣ q (rot N a d v) - q v ∧ 25 ∣ (rot N a d v).2.2 - (v.2.2+5*v.1) ∧ 5 ∣ (rot N a d v).1 - v.1 := by
  rcases v with ⟨x,y,z⟩
  obtain ⟨k,hk⟩ := h
  obtain ⟨u,hu⟩ := ha
  obtain ⟨w,hw⟩ := hd
  obtain ⟨m,hm⟩ := (show (25 : Int) ∣ (N : Int) from Int.ofNat_dvd.mpr h25)
  have hr := Int.emod_add_mul_ediv (a*x-d*z) (N:Int)
  have hs := Int.emod_add_mul_ediv (d*x+a*z) (N:Int)
  dsimp [rot, q, inside]
  generalize (a*x-d*z) % (N:Int) = r at *
  generalize (d*x+a*z) % (N:Int) = s at *
  generalize (a*x-d*z) / (N:Int) = i at *
  generalize (d*x+a*z) / (N:Int) = j at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hx,hx',_,_,hz,hz'⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · apply mod_of_dvd hx hx'
      refine ⟨k*x-a*i-d*j, ?_⟩
      grind
    · apply mod_of_dvd hz hz'
      refine ⟨k*z+d*i-a*j, ?_⟩
      grind
  · refine ⟨k*(x^2+z^2)-i*(r+(a*x-d*z))-j*(s+(d*x+a*z)), ?_⟩
    grind
  · refine ⟨w*x+u*z-m*j, ?_⟩
    grind
  · refine ⟨5*(u*x-w*z-m*i)-z, ?_⟩
    grind
/- Repetition of powers gives a generalized inverse even if 101 divides N. -/
theorem repeatBounded (n : Nat) (f : Nat → Int) (h : ∀ i, 0 ≤ f i ∧ f i < n) :
    ∃ i j, i < j ∧ f i = f j := by
  induction n generalizing f with
  | zero => have := h 0; omega
  | succ n ih =>
    by_cases ht : ∃ i, f i = n
    · obtain ⟨i,hi⟩ := ht
      by_cases ht' : ∃ j, i < j ∧ f j = n
      · obtain ⟨j,hj,he⟩ := ht'
        exact ⟨i,j,hj,hi.trans he.symm⟩
      have hb (k : Nat) : 0 ≤ f (i+1+k) ∧ f (i+1+k) < n := by
        have := h (i+1+k)
        have : f (i+1+k) ≠ n := fun he => ht' ⟨_, by omega, he⟩
        omega
      obtain ⟨j,k,hjk,he⟩ := ih (fun k => f (i+1+k)) hb
      exact ⟨i+1+j, i+1+k, by omega, he⟩
    · apply ih f
      intro i
      have := h i
      have : f i ≠ n := fun he => ht ⟨_,he⟩
      omega

theorem powerInverse (N : Nat) (hn : 0 < N) (b : Int) :
    ∃ m : Nat, (N:Int) ∣ (b ^ m)^2 * b - b ^ m := by
  obtain ⟨i, j, hij, he⟩ := repeatBounded N (fun k => b^k % N)
    (fun _ => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩)
  let r := j - i - 1
  have step (k : Nat) : b^(i+k+(r+1)) % N = b^(i+k) % N := by
    change b^i % N = b^j % N at he
    rw [show i+k+(r+1) = j+k by unfold r; omega, Int.pow_add, Int.pow_add b i,
      Int.mul_emod, ← he, ← Int.mul_emod]
  have cyclePow (k t : Nat) : b^(i+k+(r+1)*t) % N = b^(i+k) % N := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_assoc i k, step, ← Nat.add_assoc, ih]
  let m := i+r*(i+1)
  refine ⟨m, ?_⟩
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.pow_mul, ← Int.pow_succ, show (m*2).succ = i+r*(i+1)+(r+1)*(i+1) by unfold m; grind]
  exact cyclePow _ _

theorem turn (N : Nat) (hn : 0 < N) :
    ∃ a d : Int, (N:Int) ∣ a^2+d^2-1 ∧ 25 ∣ a-1 ∧ 25 ∣ d-5 := by
  obtain ⟨m,hm⟩ := powerInverse N hn 101
  let v := (101:Int)^m
  have hv : v % 25 = 1 := by
    unfold v
    clear v hm
    induction m with
    | zero => decide
    | succ m ih => rw [Int.pow_succ, Int.mul_emod, ih]; decide
  refine ⟨1-200*v, -20*v, ?_, by omega, by omega⟩
  rw [show (1-200*v)^2+(-20*v)^2-1 = 400*(v^2*101-v) by grind]
  exact Int.dvd_mul_of_dvd_right hm


theorem residue (x : Int) :
    (5 ∣ x ∧ 25 ∣ x^2) ∨ (¬5 ∣ x ∧ (x^2 % 5 = 1 ∨ x^2 % 5 = 4)) := by
  by_cases h : 5 ∣ x
  · exact Or.inl ⟨h,by obtain ⟨a,ha⟩ := h; exact ⟨a*a,by grind⟩⟩
  right
  refine ⟨h,?_⟩
  rw [show x^2=x*x by grind,Int.mul_emod]
  have e : x%5 = 1 ∨ x%5 = 2 ∨ x%5 = 3 ∨ x%5 = 4 := by omega
  rcases e with e|e|e|e <;> rw [e] <;> decide

def ind (k z : Int) : Int := if k ∣ z then 1 else 0

theorem one (v : T) (h5 : 5 ∣ q v) (h25 : ¬25 ∣ q v) :
    ind 5 v.1 + ind 5 v.2.1 + ind 5 v.2.2 = 1 := by
  unfold q at *
  rcases residue v.1 with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    rcases residue v.2.1 with ⟨h3,h4⟩|⟨h3,h4⟩ <;>
    rcases residue v.2.2 with ⟨h5',h6⟩|⟨h5',h6⟩ <;>
    simp only [ind,h1,h3,h5',if_false,if_true] <;> omega

theorem five (x z : Int) (h : ¬5 ∣ x ∨ ¬5 ∣ z) :
    ind 25 z + ind 25 (z+5*x) + ind 25 (z+10*x) + ind 25 (z+15*x) +
    ind 25 (z+20*x) = ind 5 z := by
  by_cases hz : 5 ∣ z
  · have hx := h.resolve_right (by omega)
    have hx' : x%5 = 1 ∨ x%5 = 2 ∨ x%5 = 3 ∨ x%5 = 4 := by omega
    have hz' : z%25 = 0 ∨ z%25 = 5 ∨ z%25 = 10 ∨ z%25 = 15 ∨ z%25 = 20 := by omega
    simp only [ind, hz, if_true]
    rcases hx' with h1|h1|h1|h1 <;> rcases hz' with h2|h2|h2|h2|h2 <;>
      (repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]) <;> decide
  · unfold ind
    (repeat' split) <;> omega

theorem sumPerm {l l' : List Int} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2


theorem invariant (l : List T) (f : T → T) (h : (l.map f).Perm l)
    (u v : T → Int) (e : ∀ x, u (f x) = v x) : (l.map u).sum = (l.map v).sum := by
  have a := sumPerm (h.map u)
  rw [List.map_map, show u ∘ f = v from funext e] at a
  exact a.symm

def shell (N : Nat) (r : Int) := (cube N).filter fun v => decide ((N:Int) ∣ q v - r)

theorem onShell (N : Nat) (r : Int) (f : T → T) (hp : ((cube N).map f).Perm (cube N))
    (he : ∀ v, (N:Int) ∣ q (f v) - q v) : ((shell N r).map f).Perm (shell N r) := by
  let p := fun v => decide ((N:Int) ∣ q v - r)
  have eq : p ∘ f = p := by
    funext v
    have hh : (N:Int) ∣ q (f v) - r ↔ (N:Int) ∣ q v - r := by
      constructor
      · intro h
        rw [show q v - r = (q (f v) - r) - (q (f v) - q v) by omega]
        exact Int.dvd_sub h (he v)
      · intro h
        rw [show q (f v) - r = (q (f v) - q v) + (q v - r) by omega]
        exact Int.dvd_add (he v) h
    simp only [Function.comp_apply,p,hh]
  have h := hp.filter p
  rw [List.filter_map, eq] at h
  exact h

def shift (i : Int) (v : T) := ind 25 (v.2.2 + 5*i*v.1)
def pick (v : T) := ind 5 v.2.2

theorem shiftEq (N : Nat) (hn : 0 < N) (h25 : 25 ∣ N) (r : Int) (i : Int) :
    ((shell N r).map (shift i)).sum = ((shell N r).map (shift (i+1))).sum := by
  obtain ⟨a,d,h,ha,hd⟩ := turn N hn
  have e := props N hn h25 a d h ha hd
  have hf : ∀ v, inside N v → inside N (rot N a d v) := by
    intro v hv
    exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega),hv.2.2.1,
      hv.2.2.2.1,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have hp := perm N (rot N a d) (rot N a (-d)) hf (fun v => (e v).1)
  apply invariant _ _ (onShell N r _ hp (fun v => (e v).2.1))
  intro v
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := (e v).2.2
  have he : (rot N a d v).2.2 + 5*i*(rot N a d v).1 =
      v.2.2 + 5*(i+1)*v.1 + 25*(j+i*k) := by grind
  unfold shift ind
  rw [he]
  split <;> split <;> omega

def cyc (v : T) : T := (v.2.2,v.1,v.2.1)

theorem cyclic (N : Nat) (r : Int) :
    ((shell N r).map cyc).Perm (shell N r) := by
  apply onShell N r
  · apply perm N cyc (fun v => cyc (cyc v))
    · intro v hv
      unfold inside at hv
      simp only [cyc,inside]
      omega
    · intro v _
      rfl
  · intro v
    exact ⟨0,by simp only [q,cyc,Int.mul_zero]; omega⟩

/- Sum both pointwise identities over the same list. -/
theorem aggregate (l : List T) (hv : ∀ v ∈ l, ind 5 v.1 + ind 5 v.2.1 + ind 5 v.2.2 = 1) :
    (l.map (fun v => (1:Int)-15*(if 25 ∣ v.2.2 then 1 else 0))).sum =
    (l.map (fun v => ind 5 v.1)).sum + (l.map (fun v => ind 5 v.2.1)).sum +
    (l.map pick).sum - 15*(l.map (shift 0)).sum ∧
    (l.map (shift 0)).sum + (l.map (shift 1)).sum + (l.map (shift 2)).sum +
    (l.map (shift 3)).sum + (l.map (shift 4)).sum = (l.map pick).sum := by
  induction l with
  | nil => decide
  | cons v l ih =>
    specialize ih (fun w hw => hv w (List.mem_cons_of_mem _ hw))
    have ho := hv v (by simp)
    have hn : ¬5 ∣ v.1 ∨ ¬5 ∣ v.2.2 := by
      unfold ind at ho
      split at ho <;> split at ho <;> split at ho <;> omega
    have hf := five v.1 v.2.2 hn
    simp only [List.map_cons,List.sum_cons]
    have h0 : shift 0 v = (if 25 ∣ v.2.2 then 1 else 0) := by simp [shift,ind]
    change ind 5 v.1 + ind 5 v.2.1 + pick v = 1 at ho
    have aux : shift 0 v + shift 1 v + shift 2 v + shift 3 v + shift 4 v = pick v := by
      simp only [shift, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.mul_one]
      exact hf
    omega
end Bal12

open Bal12

theorem OMA.solution : OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro N hn hN r hr hr'
  have hv (v : T) (h : v ∈ shell N r) : ind 5 v.1 + ind 5 v.2.1 + ind 5 v.2.2 = 1 := by
    have he : (N:Int) ∣ q v - r := of_decide_eq_true (List.mem_filter.mp h).2
    have he' : 25 ∣ q v - r := Int.dvd_trans (Int.ofNat_dvd.mpr hN) he
    exact one v (by omega) (by omega)
  obtain ⟨ha,hb⟩ := aggregate _ hv
  have h1 := invariant _ _ (cyclic N r) (fun v => ind 5 v.1) pick (fun _ => rfl)
  have h2 := invariant _ _ (cyclic N r) (fun v => ind 5 v.2.1) (fun v => ind 5 v.1) (fun _ => rfl)
  have h3 := shiftEq N hn hN r 0
  have h4 := shiftEq N hn hN r 1
  have h5 := shiftEq N hn hN r 2
  have h6 := shiftEq N hn hN r 3
  change ((shell N r).map (fun v => (1:Int)-15*(if 25 ∣ v.2.2 then 1 else 0))).sum = 0
  rw [ha]
  simp only [show (0:Int)+1=1 by decide, show (1:Int)+1=2 by decide, show (2:Int)+1=3 by decide, show (3:Int)+1=4 by decide] at h3 h4 h5 h6
  omega
