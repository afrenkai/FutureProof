#!/bin/bash -l
#SBATCH --job-name=dsl-infill
#SBATCH --partition=short
#SBATCH --gres=gpu:L40S:1
#SBATCH --cpus-per-task=4
#SBATCH --mem=64G
#SBATCH --time=1-00:00:00
#SBATCH --chdir=/scratch/afrenk/parallel-proof/benchmarks/repair-context
#SBATCH --output=/scratch/afrenk/parallel-proof/benchmarks/repair-context/results/%j.log

set -euo pipefail
module load cuda/12.9.0
export PATH="/home/afrenk/.local/bin:$PATH"
export UV_CACHE_DIR=/scratch/afrenk/uv-cache
export HF_HOME=/scratch/afrenk/huggingface
export HF_TOKEN_PATH=/home/afrenk/.cache/huggingface/token
export OMP_NUM_THREADS="$SLURM_CPUS_PER_TASK"
export TOKENIZERS_PARALLELISM=false
export HF_HUB_DISABLE_PROGRESS_BARS=1
export TQDM_DISABLE=1
nvidia-smi --query-gpu=name,memory.total,memory.free --format=csv
uv run --locked --extra illada -m evaluation.generate --model illada --context-profile results/illada-context.json --output results/illada-large.jsonl
uv run --locked --extra llada21 -m evaluation.generate --model llada21 --context-profile results/llada21-context.json --output results/llada21-large.jsonl
