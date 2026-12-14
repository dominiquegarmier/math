export PATH := env("HOME") + "/.elan/bin:" + env("PATH")
lake := "sh scripts/lean-run lake"

# List the commands.
default:
    @just --list --unsorted

# Get Mathlib and the cache index for the pinned Tau Ceti release.
setup:
    {{ lake }} exe cache get
    {{ lake }} cache get --package=TauCeti --mappings-only

# Compile the proofs. Treat warnings as errors.
build:
    {{ lake }} build --wfail

# Compile a single module and its imports.
module name:
    {{ lake }} build --wfail +{{ quote(name) }}

# Check a Lean file with the current project dependencies.
file path:
    {{ lake }} env lean -DautoImplicit=false -Dlinter.mathlibStandardSet=true {{ quote(path) }}

# Update the imports in Math.lean and apply Mathlib's automatic style fixes.
fmt:
    # mk_all returns the number of files it changed. Verify any update.
    {{ lake }} exe mk_all --module || {{ lake }} exe mk_all --module --check
    {{ lake }} exe lint-style --fix Math

# Check the imports, source style, and Lean declarations.
lint: build
    {{ lake }} exe mk_all --module --check
    {{ lake }} exe lint-style Math
    {{ lake }} lint -- --no-build Math

# Check the axioms of all declarations in the project.
axioms: build
    {{ lake }} env lean scripts/Axioms.lean

# Check the three original Ratner statements from the Tau Ceti roadmap.
ratner: build
    {{ lake }} env lean -DautoImplicit=false -DwarningAsError=true scripts/Ratner.lean

# Build the library and check its style, axioms, and roadmap statements.
check: lint axioms ratner

# Export the three proofs and check them again with the Lean kernel.
replay: ratner
    LEAN_NUM_THREADS=1 sh scripts/lean-run sh scripts/replay

# Remove project build files and keep the compiled dependencies.
clean:
    {{ lake }} clean math
