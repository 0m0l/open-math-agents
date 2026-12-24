import OMAReductions.R_oeis_a288250_R1_H2_R1

-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/reductions/oeis-a288250.R1.H2.R1.lean#L133-L158 (via LTS Wiki)
-- Integer test by @Deldor14, following the validity test of @nixhound.
-- Construction by Tom Sirgedas, https://dxdy.ru/topic113868-75.html
--
-- Start with the seven vertices (in zero-based coordinates)
-- (2,1), (3,3), (1,2), (0,n-2), (n-3,n-1), (n-1,n-3), (n-2,0).
-- Insert unused coordinates on the first two arcs, removing a triangle
-- of area 1/2 at each step. The search only supplies the data below.
-- Lean checks the resulting cycles directly, including every symmetry.

namespace PolygonCertificates

open OMA.S_oeis_a288250 OMA.R_oeis_a288250_R1_H2_R1

/-- The two base-32 words hold the x and y permutations, least significant
digit first. All coordinates are checked for injectivity after decoding. -/
abbrev Code := ℕ × ℕ

def coord {n : ℕ} (a : ℕ) (i : Fin n) : Fin n :=
  ⟨a / 32^i.val % 32 % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def vertex (n : ℕ) (c : Code) (i : Fin n) : ℤ × ℤ :=
  ((coord c.1 i).val + 1, (coord c.2 i).val + 1)

/-- Shoelace area, coordinate injectivity and the integer segment test. -/
def check (n : ℕ) (c : Code) : Bool :=
  let v := vertex n c
  decide (twiceArea v = 2*n^2 - 9*(n-1) ∧
    ∀ i j : Fin n, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      coord c.1 i ≠ coord c.1 j ∧ coord c.2 i ≠ coord c.2 j ∧
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D)))

def moves : List (Bool × Bool × Bool) :=
  [(false,false,false), (false,false,true), (false,true,false), (false,true,true),
   (true,false,false), (true,false,true), (true,true,false), (true,true,true)]

/-- The row consists of the eight residues required in H2. -/
def block (n : ℕ) (c : Code) : List ℕ :=
  moves.map fun t =>
    let v i := symm n t.1 t.2.1 t.2.2 (vertex n c i)
    (∑ i : Fin n, 2^(ecode n (v i) (v (nextVertex i)) % 61)) % 2305843009213693951

/-- Only residues from different rows need to be distinct. -/
def separated (a b : List ℕ) : Bool :=
  a.all fun x => !b.contains x
def Target (n : ℕ) : Prop :=
  ∃ rows : List (List ℕ),
    ([6,3,3,6,19,36,61] : List ℕ).getD (n-22) 0 ≤ rows.length ∧
    rows.Pairwise (fun a b => ∀ x ∈ a, x ∉ b) ∧
    ∀ r ∈ rows, ∃ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 2*n^2-9*(n-1) ∧
      ∀ t : Bool × Bool × Bool,
        let v i := symm n t.1 t.2.1 t.2.2 (point p.1 p.2 i)
        (∑ i : Fin n, 2^(ecode n (v i) (v (nextVertex i)) % 61)) % 2305843009213693951 ∈ r

theorem certify (n : ℕ) (l : List Code)
    (size : ([6,3,3,6,19,36,61] : List ℕ).getD (n-22) 0 ≤ l.length)
    (ok : l.all (check n) = true)
    (sep : (l.map (block n)).Pairwise (fun a b => separated a b = true)) :
    Target n := by
  refine ⟨l.map (block n), by simpa only [List.length_map] using size, ?_, ?_⟩
  · refine sep.imp ?_
    intro a b h x hx
    have e := List.all_eq_true.mp h x hx
    simpa using e
  · intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    have test := List.all_eq_true.mp ok c hc
    simp only [check, decide_eq_true_eq] at test
    obtain ⟨area, pair⟩ := test
    have cx : Function.Injective (coord (n := n) c.1) := by
      intro i j e
      exact Classical.byContradiction fun ne => (pair i j ne).1 e
    have cy : Function.Injective (coord (n := n) c.2) := by
      intro i j e
      exact Classical.byContradiction fun ne => (pair i j ne).2.1 e
    let x := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp cx)
    let y := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp cy)
    refine ⟨(x,y), (valid_integer _).mpr ?_, area, ?_⟩
    · intro i j h
      exact (pair i j h).2.2
    · intro t
      have mem : ∀ t : Bool × Bool × Bool, t ∈ moves := by decide
      exact List.mem_map_of_mem (mem t)

/-- Keep the kernel's geometric computations local to short lists. -/
abbrev Batch (n : ℕ) := {l : List Code // l.all (check n) = true}

def combine {n : ℕ} (p q : Batch n) : Batch n :=
  ⟨p.val ++ q.val, by simp only [List.all_append, p.property, q.property, Bool.and_true]⟩


def gather {n : ℕ} : List (Batch n) → Batch n
  | [] => ⟨[], rfl⟩
  | p :: ps => combine p (gather ps)

set_option maxHeartbeats 900000 in
def cycles25_1 : Batch 25 :=
  ⟨[(0x17c580129d6871a89ac64a7b61323062, 0xb62e22a22aa9a69a3e076b1d222c61),
    (0x17c5801234b2a1d668250eab26f54462, 0xb62e2238b1a25889ad4fa9e4d34061),
    (0x17c5801234b2a38eb34128ab26f54462, 0xb62e2238b1a3d2c44d6aa9e4d34061)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles25_2 : Batch 25 :=
  ⟨[(0x17c58013350e4cc91a2e4a3c2af2b062, 0xb62e22c10f4d193aae2a33a4d21c61),
    (0x17c580132e2473e4dab127821532d062, 0xb62e22b26a8ca8eab52681d0f22c61),
    (0x17c580132571239f26d587821532d062, 0xb62e22a59354654755a681d0f22c61)],
   by decide +kernel⟩

def data25 : Batch 25 :=
  gather [cycles25_1, cycles25_2]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem lower25 : Target 25 := by
  exact certify 25 data25.val (by decide) data25.property (by decide +kernel)

set_option maxHeartbeats 900000 in
def cycles26_1 : Batch 26 :=
  ⟨[(0x319b80286c8b09bece5a62aa1d86a9062, 0x17ce047751b3ac2cf5a2299194561061),
    (0x319b80285b64584df67262aa1d86a9062, 0x17ce0475ba8d9d6167a2299194561061),
    (0x319b80248b64b33915526c7796909b062, 0x17ce0449c28c33d16526a77164d8ac61)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles26_2 : Batch 26 :=
  ⟨[(0x319b80248b64b33909aaac7796909b062, 0x17ce0449c28c33d09b2aa77164d8ac61),
    (0x319b80248b64b339154aac7796909b062, 0x17ce0449c28c33d164aaa77164d8ac61),
    (0x319b802571d6a7a28935a2d9427523062, 0x17ce0459a1ac926ca355c783e3422c61)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles26_3 : Batch 26 :=
  ⟨[(0x319b802571d6a7a28935a2d9327524062, 0x17ce0459a1ac926ca355c782e3423c61),
    (0x319b8024328ee2cd145b2cd8a6157c862, 0x17ce0443c1362c9135b2aa799d46c461),
    (0x319b8024ab8af345475c2cd432899c862, 0x17ce044a38cf459a9642ab2aa6794461)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles26_4 : Batch 26 :=
  ⟨[(0x319b8024ab8af59a2a3c2cd432899c862, 0x17ce044a38cf622cd4c2ab2aa6794461),
    (0x319b8026a4951225ae5d99544cef2c062, 0x17ce045a4d52431f0759753c4cd22461),
    (0x319b8026a49512352e5d99544cef2c062, 0x17ce045a4d5243d90759753c4cd22461)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles26_5 : Batch 26 :=
  ⟨[(0x319b802661e646a9f1b3ab44c10b2c862, 0x17ce04561a6b83e32b36b4438e922861),
    (0x319b802661e647b551b3ab44c10b2c862, 0x17ce04561a6b8c1f2b36b4438e922861),
    (0x319b802661e646bd51b3ab44c10b2c862, 0x17ce04561a6b845f2b36b4438e922861)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles26_6 : Batch 26 :=
  ⟨[(0x319b802661e932354f8d9d54c10b2c862, 0x17ce04561a935c1f1959b5438e922861),
    (0x319b802661e9323daa8d9d54c10b2c862, 0x17ce04561a935c60f959b5438e922861),
    (0x319b802661e93235ea8d9d54c10b2c862, 0x17ce04561a935c22f959b5438e922861)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles26_7 : Batch 26 :=
  ⟨[(0x319b802694dcb69188816cfaaa874c462, 0x17ce04594deb711aa8a2d0aa6863b061)],
   by decide +kernel⟩

def data26 : Batch 26 :=
  gather [cycles26_1, cycles26_2, cycles26_3, cycles26_4, cycles26_5,
          cycles26_6, cycles26_7]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem lower26 : Target 26 := by
  exact certify 26 data26.val (by decide) data26.property (by decide +kernel)

set_option maxHeartbeats 900000 in
def cycles27_1 : Batch 27 :=
  ⟨[(0x67580050fa16667323555d704d9a791062, 0x31ac88efa968c8c2764dd4e4496669061),
    (0x67580048d2cd75845167d0f23299772462, 0x31ac888e2d1b694d977d4f1325505a061),
    (0x67580048d2cd75845167d0f232aec72462, 0x31ac888e2d1b694d977d4f13260a5a061)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles27_2 : Batch 27 :=
  ⟨[(0x6758004cf6a214ac9713d8ae25d5362462, 0x31ac88d07b236bcd723d4ad2512e52061),
    (0x6758004cb924ee45a6f8b2f4854ad22862, 0x31ac88cdba8ef456708bad25d0ac22461),
    (0x6758004cb4c8ee45a6f8b2f4854ad22862, 0x31ac88cd55cef456708bad25d0ac22461)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles27_3 : Batch 27 :=
  ⟨[(0x6758004887255269a8785e366566f2ac62, 0x31ac8889b2d9781aa77d1b344a2e2a861),
    (0x6758004887254d91a8785e366566f2ac62, 0x31ac8889b2d90b9aa77d1b344a2e2a861),
    (0x6758004874a1eb719a5a42b78d95393062, 0x31ac88886aaeea998593e764d0f182c61)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles27_4 : Batch 27 :=
  ⟨[(0x6758004874a1eb71a05a36b78d95393062, 0x31ac88886aaeea99e5932764d0f182c61),
    (0x6758004cd42e493d2178d9d554caf23062, 0x31ac88d14b6ea3ce167d594448ae22c61),
    (0x6758004cd425723d2178d9d554caf23062, 0x31ac88d14a9b73ce167d594448ae22c61)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles27_5 : Batch 27 :=
  ⟨[(0x6758004cd42d323d2178d9d554caf23062, 0x31ac88d14b5573ce167d594448ae22c61),
    (0x67580048772146a4176bb2356cd322bc62, 0x31ac8888ba9a69c195b25f45c8f12b861),
    (0x67580048772146a2e16bb2356cd322bc62, 0x31ac8888ba9a69b215b25f45c8f12b861)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles27_6 : Batch 27 :=
  ⟨[(0x6758004887996c9a4f695dd46d4b154062, 0x31ac8889999aeba8f5959915d0b043c61),
    (0x6758004b043d5564d6e498f7951b624462, 0x31ac88b44c5776cd8e518f67c91524061),
    (0x67580048d32d0c9a64a83ce5bd1d58d862, 0x31ac88923b52ebaa8b83d05b44d365461)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles27_7 : Batch 27 :=
  ⟨[(0x6758004d12354f956d464d37438eb81462, 0x31ac88b153dd095af45cd153b0c969061),
    (0x6758004cb7a2ae892776d9544c0ec91462, 0x31ac88ab81eb19b69765932438ca79061),
    (0x6758004cf5a2ae892776d9544c0ec91462, 0x31ac88b059eb19b69765932438ca79061)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles27_8 : Batch 27 :=
  ⟨[(0x6758004cc3bd124d5d124ef65c15469462, 0x31ac88ac33cf2456336d2f65393059061),
    (0x6758004cc3bd124daae892775c15469462, 0x31ac88ac33cf245ab19b6975393059061),
    (0x6758004d44d50f23612bbac75c5532b062, 0x31ac88b4555915c253bb6c64b90f21c61)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles27_9 : Batch 27 :=
  ⟨[(0x6758004d35912863db48de16554f22b862, 0x31ac88b361d6a6c5d495df64d4d022061),
    (0x6758004d492a246a5cbb5d9544cef2c062, 0x31ac88b49aa487b20eb5d753c4cd22461),
    (0x6758004cd591f68c93765514728f32c062, 0x31ac88ae6a21694d975d4f47a8d122461)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles27_10 : Batch 27 :=
  ⟨[(0x6758004ca6ac8fb4649bb2a8a38f32c062, 0x31ac88aa73510b4a6cbaea7a3cd122461),
    (0x6758004cd5b947a3ea48c937659132c062, 0x31ac88ae6bd46a42a894d975d8f122461),
    (0x6758004ca6adc7a3ea48c937659132c062, 0x31ac88aa735e6a42a894d975d8f122461)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles27_11 : Batch 27 :=
  ⟨[(0x6758004d59bd306917671e88bb22a2c862, 0x31ac88b6ac9b38b21771a877a56822861),
    (0x6758004ceacde98348bb1e88bb22a2c862, 0x31ac88aeb564d9c590b9a877a56822861),
    (0x6758004d58ce095b1e46d9c8b9e8a2c862, 0x31ac88b69d2496362b85dc7a99e822861)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles27_12 : Batch 27 :=
  ⟨[(0x6758004d58ce0962de46d9c8b9e8a2c862, 0x31ac88b69d2496b22b85dc7a99e822861),
    (0x6758004cd839e7a922a9dd964d10b2c862, 0x31ac88ad8b9e6ab270a5d76448e922861),
    (0x6758004d592a245c18ebb6c944cef2d062, 0x31ac88b59aa49751f0bb2c83c4cd22c61)],
   by decide +kernel⟩

def data27 : Batch 27 :=
  gather [cycles27_1, cycles27_2, cycles27_3, cycles27_4, cycles27_5,
          cycles27_6, cycles27_7, cycles27_8, cycles27_9, cycles27_10,
          cycles27_11, cycles27_12]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem lower27 : Target 27 := by
  exact certify 27 data27.val (by decide) data27.property (by decide +kernel)

set_option maxHeartbeats 900000 in
def cycles28_1 : Batch 28 :=
  ⟨[(0xd6f200950e4d4d164f10bb6cba2a4779062, 0x677a114ee455b38d30fbb2ca9260659061),
    (0xd6f2009dc964d48ac712bbecba1a0569062, 0x677a11e4a76168a46f0b36a9999e561061),
    (0xd6f2009dc962a68ac712bbecba1a0569062, 0x677a11e4a72f08a46f0b36a9999e561061)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_2 : Batch 28 :=
  ⟨[(0xd6f200a2d15c1b22d30cbaa6979ea433862, 0x677a11ed364a147570bba628699e42a861),
    (0xd6f20092454c1545ddd534f0d6450f3d862, 0x677a112654413455e567570c5bced34461),
    (0xd6f20091872c9534c2f1b3ab432db87a062, 0x677a111e82cd946cb11bbad53255059c61)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_3 : Batch 28 :=
  ⟨[(0xd6f20091872c9534c2f68d5d432db87a062, 0x677a111e82cd946cb178d9d53255059c61),
    (0xd6f20091872c9534c2f1b3ab432f0d7a062, 0x677a111e82cd946cb11bbad53260a59c61),
    (0xd6f20091872c9534c2f68d5d432f0d7a062, 0x677a111e82cd946cb178d9d53260a59c61)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_4 : Batch 28 :=
  ⟨[(0xd6f20090ec2c9534c2f1b3ab432db87a062, 0x677a1110f2cd946cb11bbad53255059c61),
    (0xd6f20090ec2c9534c2f68d5d432db87a062, 0x677a1110f2cd946cb178d9d53255059c61),
    (0xd6f20090ec2c9534c2f1b3ab432f0d7a062, 0x677a1110f2cd946cb11bbad53260a59c61)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_5 : Batch 28 :=
  ⟨[(0xd6f20090ec2c9534c2f68d5d432f0d7a062, 0x677a1110f2cd946cb178d9d53260a59c61),
    (0xd6f200916e3beb0650b63226aba5b894462, 0x677a11190547126d8b731e69aa1747b861),
    (0xd6f200916e79e15650b63226aba5b2c4462, 0x677a111908aa586d8b731e69aa16fa3861)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_6 : Batch 28 :=
  ⟨[(0xd6f2009205aa22f54aeeb1ccdc326ba2462, 0x677a11225b32727d30eb9ccbaaa096a061),
    (0xd6f20094e96a1c6a92375e2969c9ec82862, 0x677a1150dc2aa6a11f65de538c18772461),
    (0xd6f20094e96a1c6a9151baf14b4e4f64062, 0x677a1150dc2aa6a112fb2ef29c60c3b861)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_7 : Batch 28 :=
  ⟨[(0xd6f2009d93521e9bd2126e2b1b18ae22c62, 0x677a11dd85a209b52327de6ca98ad22861),
    (0xd6f2009d8a9a1e9bd2126e2b1b18ae22c62, 0x677a11dcbc2209b52327de6ca98ad22861),
    (0xd6f20098ec9a90f4de90937158d8ae22c62, 0x677a118eec2d104da9193ef3654ad22861)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_8 : Batch 28 :=
  ⟨[(0xd6f20098ec54d0f4de90937158d8ae22c62, 0x677a118ee5e1104da9193ef3654ad22861),
    (0xd6f2009dc964d48ac712bbecba18b023462, 0x677a11e4a76168a46f0b36a9998af23061),
    (0xd6f2009dc962a68ac712bbecba18b023462, 0x677a11e4a72f08a46f0b36a9998af23061)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_9 : Batch 28 :=
  ⟨[(0xd6f20098ee4b26a4563895df65d0b023462, 0x677a118f253b0b45237859b54ccaf23061),
    (0xd6f20098ee4b1534563895df65d0b023462, 0x677a118f25397845237859b54ccaf23061),
    (0xd6f200950b4b9503e0d325df4b464cab462, 0x677a115305d9b83dcd225551a39e89b061)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_10 : Batch 28 :=
  ⟨[(0xd6f200950b4b9503e0d325df4b4a2cab462, 0x677a115305d9b83dcd225551a3dc89b061),
    (0xd6f200990b4b9503e0b325e8fb464cab462, 0x677a119305d9b83dcb22562aa39e89b061),
    (0xd6f200990b4b9503e0b325e8fb4a2cab462, 0x677a119305d9b83dcb22562aa3dc89b061)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_11 : Batch 28 :=
  ⟨[(0xd6f2009d526ade8ba706b42aca4cb123862, 0x677a11d767b228c26e6aba8a9c8b023461),
    (0xd6f2009e4a6ade8ba706b42aca4cb123862, 0x677a11ecb7b228c26e6aba8a9c8b023461),
    (0xd6f2009d526ade8ba706b42b464cb123862, 0x677a11d767b228c26e6aba93548b023461)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_12 : Batch 28 :=
  ⟨[(0xd6f2009e4a6ade8ba706b42b464cb123862, 0x677a11ecb7b228c26e6aba93548b023461),
    (0xd6f20096b733d8792130c36d15517323862, 0x677a11697441cab2d91c1eaf34d3223461),
    (0xd6f20095a8325543dd9284f0b8d9d523c62, 0x677a11609329783d9b28cee87d59423861)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_13 : Batch 28 :=
  ⟨[(0xd6f20095a8499543dd9284f0b8d9d523c62, 0x677a11609519783d9b28cee87d59423861),
    (0xd6f200912b7aaa569ac89d30cbc9d13c062, 0x677a1114da2f0571ae894ec9ac5903bc61),
    (0xd6f200912e43d9331eadb62575d0b154062, 0x677a11151649d731e8dae1764ccb043c61)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_14 : Batch 28 :=
  ⟨[(0xd6f20094eb43cd4629aeae2379593324062, 0x677a1151155cd362daea6136854f223c61),
    (0xd6f200950f4ace6a4597961b67555324062, 0x677a115385b8e69c5b685d556511223c61),
    (0xd6f20096cc3450f49dcdc2a779557424062, 0x677a116ac3e1525a1cdb9a368513323c61)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_15 : Batch 28 :=
  ⟨[(0xd6f20096cd61a287a4eec2a779557424062, 0x677a116ad61f0a92d0eb9a368513323c61),
    (0xd6f200950d4c155598f7762927cd9624462, 0x677a115345cd98698f675e4f5451524061),
    (0xd6f20090ec2cd06aaec9845b895dea75062, 0x677a1110f2e126a2eaa845d7959a764c61)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_16 : Batch 28 :=
  ⟨[(0xd6f200912b831ea334f1462b2a4dd72d862, 0x677a1114dc3e8b338f245e6c8c1362d461),
    (0xd6f20090ec43ccb2dd5883651aa66ea5862, 0x677a111345e0f02d957621ee99a2d95461),
    (0xd6f20091e66a24ab2e2971cb89b2b485c62, 0x677a112a77a68bc322a720b781a726d861)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_17 : Batch 28 :=
  ⟨[(0xd6f200996f455d124ef86d9544c0ec91462, 0x677a115703d6336d2f865932438ca79061),
    (0xd6f20099eb455d124ef86d9544c0ec91462, 0x677a1160b3d6336d2f865932438ca79061),
    (0xd6f200994b732478a2d325db4c261579462, 0x677a1154b7b26689ed44de15c21d269061)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_18 : Batch 28 :=
  ⟨[(0xd6f200996a732478a2d325db4c261579462, 0x677a1156a7b26689ed44de15c21d269061),
    (0xd6f2009a89aa1e46c257c3ac75c5532b062, 0x677a1168aab22b84a77c36c64b90f21c61),
    (0xd6f2009a297a20d24aabb3a6c3e1572d062, 0x677a1164982a2f44eeec368c358f522c61)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_19 : Batch 28 :=
  ⟨[(0xd6f20099b32468f86197729124d4eb2d862, 0x677a115d56d2d08e1777a8f244cc923061),
    (0xd6f200996e6cc91a430f44937554ec2d862, 0x677a1156f755b4b47103c9174ccca23061),
    (0xd6f20098ef4493764c917570b82a8d2d862, 0x677a114cf3c9178d5b49db0a7260b23061)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_20 : Batch 28 :=
  ⟨[(0xd6f20099e79213764c917570b82a8d2d862, 0x677a115e691d178d5b49db0a7260b23061),
    (0xd6f2009a246cd984deb25b948a1e0f2d862, 0x677a116698563845ed45bd47919cd23061),
    (0xd6f200996e5448d9b309bd648a1e0f2d862, 0x677a1156f54d30ac708bda87919cd23061)],
   by decide +kernel⟩

set_option maxHeartbeats 900000 in
def cycles28_21 : Batch 28 :=
  ⟨[(0xd6f20099a9749e485e366566a41e8b2e062, 0x677a115cb7d2489e23765aaa39a0923461)],
   by decide +kernel⟩

def data28 : Batch 28 :=
  gather [cycles28_1, cycles28_2, cycles28_3, cycles28_4, cycles28_5,
          cycles28_6, cycles28_7, cycles28_8, cycles28_9, cycles28_10,
          cycles28_11, cycles28_12, cycles28_13, cycles28_14, cycles28_15,
          cycles28_16, cycles28_17, cycles28_18, cycles28_19, cycles28_20,
          cycles28_21]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem lower28 : Target 28 := by
  exact certify 28 data28.val (by decide) data28.property (by decide +kernel)

end PolygonCertificates

open PolygonCertificates in
theorem OMA.solution : OMA.R_oeis_a288250_R1_H2_R1.H2 := by
  intro n lo hi
  have cases' : n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 := by omega
  rcases cases' with rfl | rfl | rfl | rfl
  · exact lower25
  · exact lower26
  · exact lower27
  · exact lower28
