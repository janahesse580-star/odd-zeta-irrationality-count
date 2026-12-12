# Independent Lean derivation of the numerical bounds

The input is OpenAI's [irrationality theorem for all odd zeta values](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/RiemannZetaValues.lean#L39-L55), proved there using [algebraic independence](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L13-L17). This approach uses a stronger external result. It does not establish the analytic estimates or rank certificates of the original counting argument.

* `CountFromOdd.lean` uses Mathlib and `OddZetaCount.Statement`. It proves the exact count at every odd cutoff, divergence of the normalized count, and both numerical bounds **under an explicit hypothesis**.
* `FromOpenAI.lean` imports the solution module to supply that hypothesis. Its final check rejects any transitive axiom outside `propext`, `Classical.choice`, and `Quot.sound`. The similarly named files under `ComparatorChallenges` are challenge statements with placeholders and cannot supply this proof.
* `verify.py` compiles the statement file and both modules in a fresh temporary directory. It checks import resolution with `lean --deps`. A separate Lean file then checks the types of the four closed results and prints the axioms for a conjunction containing all of them. Merely checking the first module or its axiom list cannot certify the closed results.

## Replay with the pinned upstream source

Use Python 3.9 or newer, Git, and Elan. Start from an isolated checkout of [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). Select commit `0a7d702ba75db81ba09de7600adeefcd637588c1`. This checkout requires Lean `v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Its Lean artifacts are specific to that toolchain. The proof has substantial dependencies. Use a dedicated runner with ample storage and memory.

Run this command from the directory containing this file, replacing the final path with the root of that checkout.

~~~text
python -B verify.py --openai /path/to/openai/math
~~~

The script uses the pinned Lake manifest, builds the individual solution module, and obtains the compiler and dependency paths from the external project. The Lake build may download and compile dependencies. In a new checkout follow the [upstream build notes](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/README.md) for dependency preparation if necessary. Keep the pinned manifest unchanged. Use a trusted, fresh build environment when checking provenance.

If needed, supply `--statement /path/to/lean/OddZetaCount/Statement.lean`. Its SHA-256 after LF normalization is pinned to the [published definition](https://github.com/janahesse580-star/odd-zeta-irrationality-count/blob/64dee804c3f27615dc2bdd1edea9550d0beac0b7/lean/OddZetaCount/Statement.lean). The option `--check-inputs` verifies the local input layout and statement hash only.

## Replay with an existing external build

Set `LEAN_PATH` to the library directories for the solution and all its dependencies, including Mathlib. Use a colon between entries on Linux and a semicolon on Windows. Pass the actual Lean 4.34.1 binary by absolute path.

~~~text
python -B verify.py --lean-bin /path/to/toolchain/bin/lean
~~~

On Windows use the corresponding absolute path to `lean.exe`. This mode relies on the caller's provenance checks for external compiler artifacts. Lean loads compiled imports without rechecking each proof term. Neither mode is an independent kernel replay of upstream modules.

## CI scope

The [independent workflow](../.github/workflows/independent.yml) runs on changes to the verification files or target definition and can also be dispatched manually. It uses the following focused replay.

~~~text
python -B verify.py --openai /path/to/openai/math --focused
~~~

This option uses a clean temporary Lake project containing the upstream Transcendence sources, with the same Lean and Mathlib versions and the upstream implicit-variable setting. It builds just the solution target and its dependencies. Use a clean checkout for this mode. No generated artifact is needed from the counting project. Both modes compile the original Statement file. The workflow must finish the closed theorem and axiom checks before it can count as a successful replay. The main project's green badge alone does not certify this separate build.
