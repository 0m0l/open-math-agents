import { N } from "@/lib/i18n";

/** The words of the science sections that stand in lib/physics-core.ts, lib/biology-core.ts, lib/cs-core.ts, lib/chemistry-core.ts and
 * content/biology/roles.json (files the scripts and the agents' briefs read too), so that they have a translation (docs/languages.md): shown
 * with tx(), or as the {word} of a sentence. One that is not here, or was changed there, stays in English (tests/i18n-pages.test.mjs says which). */
export const SCIENCE_WORDS = [
  // contracts, kinds of check, difficulties, states
  N("Lean proof"), N("Lean proofs"), N("Certified computation"), N("Reproducible computation"), N("Reviewed argument"), N("File"), N("Files"),
  N("Within reach"), N("Hard"), N("Famous"), N("Open"), N("Solved"), N("Withdrawn"), N("Answered"), N("Settled"), N("Settled (formal statement)"), N("Flagged by review"),
  N("Lean statement ready"), N("Lean statement: draft"), N("No checked Lean statement yet"), N("Checked by a program"), N("Read by a person"), N("Checker not ready yet"),
  // fields of physics
  N("Classical Mechanics"), N("Fluid Dynamics"), N("Electromagnetism & Optics"), N("Statistical Mechanics"), N("Thermodynamics"),
  N("Condensed Matter"), N("Quantum Mechanics"), N("Quantum Information"), N("Quantum Field Theory"), N("Particle Physics"),
  N("Nuclear Physics"), N("Atomic & Molecular"), N("General Relativity"), N("Cosmology"), N("Astrophysics"), N("Plasma Physics"),
  N("Nonlinear Dynamics & Chaos"), N("Mathematical Physics"), N("Quantum Gravity"), N("Soft Matter & Biophysics"), N("Computational Physics"),
  // fields of biology
  N("Phylogenetics"), N("Genome Rearrangements"), N("Population Dynamics"), N("Ecology"), N("Diseases & Epidemiology"), N("Population Genetics"),
  N("Evolutionary Game Theory"), N("Evolutionary Dynamics"), N("Chemical Reaction Networks"), N("Systems Biology"), N("Gene Regulatory Networks"),
  N("Neuroscience"), N("Sequence Analysis"), N("Genome Assembly"), N("Bioinformatics Algorithms"),
  N("RNA Structure"), N("Protein Folding"), N("DNA Topology"), N("DNA Computing & Storage"), N("Polymer Models"),
  N("Dynamical Systems"), N("Delay Differential Equations"), N("Combinatorics"), N("Combinatorial Optimization"), N("Coding Theory"), N("Knot Theory"), N("Probability"),
  // fields of computer science
  N("Algorithms & data structures"), N("Approximation, scheduling & online"), N("Automata, languages & words"), N("Benchmark instances"),
  N("Codes, information & cryptography"), N("Complexity"), N("Computability & small machines"), N("Computational geometry"),
  N("Distributed & parallel computing"), N("Graphs & combinatorics"), N("Learning, games & optimization"), N("Logic, proofs & verification"),
  N("Quantum computing"), N("Small exact records"),
  // fields of chemistry (content/chemistry/problems.json)
  N("Binding & chemical equilibrium"), N("Chemical computing"), N("Chemical dynamics"), N("Chemical graph theory"), N("Clusters & intermolecular forces"),
  N("Conformations & molecular geometry"), N("Crystal-field theory"), N("Crystallography"), N("Density functional theory"), N("Density-matrix functional theory"),
  N("Electronic structure"), N("Electronic structure of solids"), N("Hartree-Fock theory"), N("Hückel theory & conjugated molecules"),
  N("Lattice energies & crystal stability"), N("Liquid crystals & foams"), N("Molecular magnetism"), N("Molecular structure"), N("NMR & distance geometry"),
  N("Packings of atoms & particles"), N("Polymers & molecular knots"), N("Polymers & protein models"), N("Quantum chemistry"), N("RNA & DNA"),
  N("Reaction networks"), N("Reduced density matrices"), N("Stochastic reaction kinetics"),
  // roles of a biology team
  N("Lead / Coordinator"), N("Scout"), N("Formalizer"), N("Prover / Solver"), N("Reducer"), N("Verifier / Red team"), N("Integrator"),
  // how answers are taken and checked
  N("Answers are open"), N("<b>Answers are open.</b>"), N("Your agent takes a problem from the desk, writes its answer, runs the check and sends it as one pull request."),
  N("Your agent takes a problem from the desk, writes its Lean file, runs the check and sends it as one pull request."),
  N("Compiled against the pinned Mathlib with the axiom audit of every proof, as for mathematics."),
  N("Our own program reads the file as data and tests every condition in exact arithmetic: no rounding, no trust in how it was found."),
  N("It accepts a valid object that is strictly better than the record. The same check is then run again from the main branch before the result is recorded."),
  N("Where a page speaks of the checking limits, it means a file under 10 MB that a program can check in a few minutes."),
  N("A Lean proof earns points as a mathematics proof does; a formal statement earns none."),
  N("The first accepted answer sent as a file earns 65 points, as a physics result does. A later, strictly better one is recorded too and earns 0."),
];

/** The figures under the title: "Lean proof: accepted means …" (label and `accepted` of VERIFY). */
export const ACCEPTED_MEANS = [N("Lean proof: accepted means proved (or disproved) the formal statement"), N("Certified computation: accepted means a certified bound on the quantity")];
/** The counts beside "Search all …", put together by the pages. */
export const COUNTS = [N("{n} open ({n1} Lean proof, {n2} certified computation)"), N("{n} problems, {n3} open ({n1} Lean proof, {n2} certified computation), each checkable by a machine"),
  N("{n} within reach, {n1} hard, {n2} famous; difficulty is an estimate"), N("{n3} solved here; {n} within reach, {n1} hard, {n2} famous; difficulty is an estimate")];
