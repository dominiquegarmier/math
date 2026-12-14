export PATH := env("HOME") + "/.elan/bin:" + env("PATH")

# List the commands.
default:
    @just --list --unsorted

# Get Mathlib and the cache index for the pinned Tau Ceti release.
setup:
    lake exe cache get
    lake cache get --package=TauCeti --mappings-only

# Compile the proofs. Treat warnings as errors.
build:
    lake build --wfail

# Update the imports in Math.lean and apply Mathlib's automatic style fixes.
fmt:
    # mk_all returns the number of files it changed. Verify any update.
    lake exe mk_all --module || lake exe mk_all --module --check
    lake exe lint-style --fix Math

# Check the imports, source style, and Lean declarations.
lint: build
    lake exe mk_all --module --check
    lake exe lint-style Math
    # Math imports every project module. Check the package in one Lean environment.
    lake lint -- --no-build Math

# Check the axioms of all declarations in the project.
axioms: build
    lake env lean scripts/Axioms.lean

# Run all proof and style checks.
check: lint axioms

# Remove project build files and keep the compiled dependencies.
clean:
    lake clean math
