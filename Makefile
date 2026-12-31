# Keep build caches local, including in a sandbox with a read-only toolchain.
unexport LEAN_PATH
export LAKE_CACHE_DIR := $(CURDIR)/.lake/artifacts
export MATHLIB_CACHE_DIR := $(CURDIR)/.lake/mathlib-cache
export MATHLIB_NO_CACHE_ON_UPDATE := 1
export LEAN_NUM_THREADS ?= 4

.PHONY: check check-all build cache

check: build
	lake --wfail test
	lake env lean -DwarningAsError=true ProofRoutes.lean

# The degree theorem also uses the pinned bounded-valence graph algorithms.
check-all: check
	python3 experiments/lee/check.py "$(GRAPH_ISO)"

build:
	lake --wfail build

# Only the mathlib imports reachable from the library and the test driver.
cache:
	lake exe cache get GraphCounting Audit
